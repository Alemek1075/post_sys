import re
import threading
from math import comb
from collections import defaultdict
from itertools import product


def parse_polynomial(expr):
    expr = expr.replace('—', '-').replace('–', '-').replace('−', '-')
    expr = re.sub(r'\s+', '', expr).lower()
    if not expr:
        return None
    tokens = re.findall(r'[a-z]|\d+|[+\-*^()]', expr)
    if ''.join(tokens) != expr:
        return None
    pos = [0]
    def peek():
        return tokens[pos[0]] if pos[0] < len(tokens) else None
    def consume():
        t = tokens[pos[0]]; pos[0] += 1; return t
    def mul_mono(m1, m2):
        d = defaultdict(int)
        for v, p in list(m1) + list(m2):
            d[v] += p
        return tuple(sorted((v, p) for v, p in d.items() if p > 0))
    def neg(p): return {m: -c for m, c in p.items()}
    def add(p1, p2):
        r = defaultdict(int, p1)
        for m, c in p2.items(): r[m] += c
        return {m: c for m, c in r.items() if c != 0}
    def mul(p1, p2):
        r = defaultdict(int)
        for m1, c1 in p1.items():
            for m2, c2 in p2.items():
                r[mul_mono(m1, m2)] += c1 * c2
        return {m: c for m, c in r.items() if c != 0}
    def power(p, n):
        if n == 0: return {(): 1}
        r = p
        for _ in range(n - 1): r = mul(r, p)
        return r
    def parse_atom():
        t = peek()
        if t == '(':
            consume(); e = parse_expr()
            if peek() != ')': raise ValueError
            consume(); return e
        if t and t.isalpha():
            consume(); return {((t, 1),): 1}
        if t and t.isdigit():
            consume(); return {(): int(t)}
        raise ValueError
    def parse_pow():
        base = parse_atom()
        while peek() == '^':
            consume(); t = peek()
            if not (t and t.isdigit()): raise ValueError
            consume(); base = power(base, int(t))
        return base
    def parse_unary():
        if peek() == '-':
            consume(); return neg(parse_pow())
        return parse_pow()
    def parse_mul():
        left = parse_unary()
        while peek() == '*':
            consume(); left = mul(left, parse_unary())
        return left
    def parse_expr():
        left = parse_mul()
        while peek() in ('+', '-'):
            op = consume(); right = parse_mul()
            left = add(left, right if op == '+' else neg(right))
        return left
    try:
        result = parse_expr()
        if pos[0] != len(tokens): return None
        return result
    except (ValueError, IndexError, TypeError):
        return None


def get_vars(poly):
    vs = set()
    for m in poly:
        for v, p in m: vs.add(v)
    return sorted(vs)


def mono_factors(m):
    if not m: return []
    vs = [v for v, p in m]; ps = [p for v, p in m]
    out = []
    for combo in product(*[range(p + 1) for p in ps]):
        if all(c == 0 for c in combo): continue
        out.append(tuple((vs[i], combo[i]) for i in range(len(combo)) if combo[i] > 0))
    return out


def collect_registers(poly):
    regs = set()
    for m in poly:
        if not m: continue
        for f in mono_factors(m): regs.add(f)
    return regs


def increment_mono(m, var):
    d = dict(m)
    if var not in d: return {}
    k = d[var]
    other = [(v, p) for v, p in m if v != var]
    res = {}
    for i in range(k):
        c = comb(k, i)
        mono = tuple(sorted(other + ([(var, i)] if i else [])))
        res[mono] = c
    return res


def poly_increment(poly, var):
    diff = defaultdict(int)
    for m, c in poly.items():
        for dm, dc in increment_mono(m, var).items():
            diff[dm] += c * dc
    return {m: c for m, c in diff.items() if c != 0}


def mono_str(m):
    if not m: return "1"
    return "·".join(v if p == 1 else f"{v}^{p}" for v, p in m)


def poly_str(poly):
    if not poly: return "0"
    items = sorted(poly.keys(), key=lambda m: (-sum(p for v, p in m), m))
    parts = []
    for m in items:
        c = poly[m]; ms = mono_str(m)
        if ms == "1": parts.append(str(c))
        elif c == 1: parts.append(ms)
        elif c == -1: parts.append(f"-{ms}")
        else: parts.append(f"{c}·{ms}")
    s = parts[0]
    for p in parts[1:]:
        s += " - " + p[1:] if p.startswith('-') else " + " + p
    return s


def reg_sort_key(m):
    if not m: return ('', 0, ())
    return (m[0][0], sum(p for v, p in m), m)


def diff_sort_key(m):
    if not m: return (1, 0, ())
    return (0, -sum(p for v, p in m), m)


def assign_letters(registers, variables):
    var_letter = {'x': 'X', 'y': 'Y', 'z': 'Z', 'o': 'O', 't': 'T'}
    used = {'R'}
    mapping = {}
    for v in variables:
        reg = ((v, 1),)
        if reg in registers:
            L = var_letter.get(v, v.upper())
            mapping[reg] = L; used.add(L)
    pool = [c for c in 'ABCDEFGHJKLMNPQUVW' if c not in used]
    others = sorted([r for r in registers if r not in mapping], key=reg_sort_key)
    for i, reg in enumerate(others):
        mapping[reg] = pool[i]
    return mapping


def to_pattern(d, mapping):
    s = ''
    for dm in sorted(d.keys(), key=diff_sort_key):
        c = d[dm]
        s += ('|' * c) if not dm else (mapping[dm] * c)
    return s


def build_register_rhs(reg, var, mapping):
    if var not in dict(reg): return mapping[reg]
    diff = increment_mono(reg, var)
    return mapping[reg] + to_pattern(diff, mapping)


def build_rule(poly, var, mapping, order):
    rhs_reg_parts = [build_register_rhs(r, var, mapping) for r in order]
    diff = poly_increment(poly, var)
    pos = {m: c for m, c in diff.items() if c > 0}
    neg = {m: -c for m, c in diff.items() if c < 0}
    lhs_R_suffix = to_pattern(neg, mapping)
    rhs_R_suffix = to_pattern(pos, mapping)
    lhs = '#'.join([mapping[r] for r in order] + ['R' + lhs_R_suffix])
    rhs = '#'.join(rhs_reg_parts + ['R' + rhs_R_suffix])
    return lhs, rhs, pos, neg


def show(n):
    return '|' * n if n > 0 else ''


def state_word(state, R, order):
    return '#'.join([show(state[r]) for r in order] + [show(R)])


def solve(expr, values):
    poly = parse_polynomial(expr)
    if poly is None:
        return None, ["НЕВИЗНАЧЕНО: некоректний вираз"]
    poly = {m: c for m, c in poly.items() if c != 0}
    variables = get_vars(poly)
    for v in variables:
        if v not in values:
            return None, [f"НЕВИЗНАЧЕНО: відсутнє значення {v}"]
        if values[v] < 0:
            return None, [f"НЕВИЗНАЧЕНО: від'ємне значення {v}"]
    const_val = poly.get((), 0)
    if const_val < 0:
        return None, ["НЕВИЗНАЧЕНО: від'ємний вільний член (f(0,...,0) < 0)"]
    registers = collect_registers(poly)
    if not variables:
        return const_val, [f"f = {const_val}"]
    mapping = assign_letters(registers, variables)
    order = sorted(registers, key=reg_sort_key)
    rules = {}
    pos_neg = {}
    for v in variables:
        try:
            lhs, rhs, pos, neg = build_rule(poly, v, mapping, order)
        except (ValueError, KeyError) as e:
            return None, [f"НЕВИЗНАЧЕНО: {e}"]
        rules[v] = (lhs, rhs)
        pos_neg[v] = (pos, neg)
    state = {r: 0 for r in order}
    R = const_val
    derivation = [(state_word(state, R, order), "аксіома")]
    rule_num = {v: i + 1 for i, v in enumerate(variables)}
    for v in variables:
        pos, neg = pos_neg[v]
        for step in range(values[v]):
            neg_at_state = sum(c * (1 if not dm else state[dm]) for dm, c in neg.items())
            if neg_at_state > R:
                return None, [
                    f"НЕВИЗНАЧЕНО: на кроці R{rule_num[v]} ({v}: {step}→{step+1}) "
                    f"потрібно споживчити {neg_at_state} паличок з R, але R = {R}",
                    "правило неприкладне; функція приймає від'ємні значення"
                ]
            new_state = {}
            for r in order:
                if v not in dict(r):
                    new_state[r] = state[r]; continue
                nv = state[r]
                for dm, dc in increment_mono(r, v).items():
                    nv += dc * (1 if not dm else state[dm])
                new_state[r] = nv
            nR = R
            for dm, dc in poly_increment(poly, v).items():
                nR += dc * (1 if not dm else state[dm])
            state = new_state; R = nR
            derivation.append((state_word(state, R, order),
                               f"R{rule_num[v]}: {v}: {step}→{step+1}"))
    return R, format_output(expr, poly, variables, values, mapping, order,
                            const_val, rules, derivation, R, rule_num, pos_neg)


def format_output(expr, poly, variables, values, mapping, order,
                  const_val, rules, derivation, R, rule_num, pos_neg):
    L = []
    bar = "=" * 78
    L.append(bar)
    L.append("  КАНОНІЧНА СИСТЕМА ПОСТА  P = (T, A, P)")
    L.append("  (правила — чисто синтаксичні продукції над {|, #}; жодних формул)")
    L.append(bar)
    L.append(f"Функція:  f({', '.join(variables)}) = {expr}")
    L.append(f"        = {poly_str(poly)}")
    L.append(f"Вхід  :  {', '.join(f'{v}={values[v]}' for v in variables)}")
    L.append("")
    L.append("──  Алфавіт  ──")
    L.append("  Термінальний  T   = { |, # }")
    L.append("  Метазмінні  S_k = { " + ", ".join(mapping[r] for r in order) + ", R }")
    L.append("")
    L.append("──  Кодування слова на стрічці  ──")
    L.append(f"  шаблон:  {'#'.join([mapping[r] for r in order] + ['R'])}")
    L.append("  (k паличок | = число k; ε = 0; # — роздільник блоків)")
    L.append("")
    L.append("──  Призначення регістрів (інваріант)  ──")
    for r in order:
        L.append(f"  {mapping[r]}  =  {mono_str(r)}")
    L.append(f"  R  =  f({', '.join(variables)})   (поточне значення функції)")
    L.append("")
    axiom = '#' * len(order) + ('|' * const_val)
    L.append("──  Множина аксіом  A  ──")
    L.append(f"  A = {{ {axiom if axiom else 'ε'} }}")
    if const_val:
        L.append(f"  усі регістри = 0; R = {const_val} (вільний член f, не залежить від входу)")
    else:
        L.append("  усі регістри = 0; f(0,…,0) = 0  ⇒  аксіома порожня в кожному блоці")
    L.append("")
    L.append("──  Множина правил  P  ──")
    L.append("  метазмінні підставляються довільними словами з T* (включно з ε)")
    for v in variables:
        lhs, rhs = rules[v]
        pos, neg = pos_neg[v]
        note = "    (літерали у LHS після R споживаються)" if neg else ""
        L.append(f"  R{rule_num[v]}  ({v}+1):  {lhs}   →   {rhs}{note}")
    L.append("")
    L.append("──  Виведення (теорема, що кодує f(вх)=рез)  ──")
    w = max(2, len(str(len(derivation) - 1)))
    L.append(f"  {' ' * w}    {derivation[0][0] if derivation[0][0] else 'ε'}")
    for i in range(1, len(derivation)):
        word, label = derivation[i]
        tag = label.split(':')[0]
        L.append(f"  ⟹ {tag:>3}  {word}")
    L.append("")
    L.append("──  Висновок  ──")
    L.append(f"  отримана теорема кодує:  f({', '.join(str(values[v]) for v in variables)}) = {R}")
    L.append(bar)
    return L


def execute_with_timeout(fn, args, seconds=5):
    box = {"r": None, "e": None, "done": False}
    def target():
        try:
            box["r"] = fn(*args)
        except Exception as e:
            box["e"] = e
        finally:
            box["done"] = True
    t = threading.Thread(target=target, daemon=True)
    t.start()
    t.join(seconds)
    if not box["done"]:
        return "TIMEOUT"
    if box["e"] is not None:
        raise box["e"]
    return box["r"]


def main():
    print("=" * 78)
    print("  Канонічна система Поста для арифметичної функції")
    print("  (чисто синтаксичні правила в алфавіті {|, #}, без зовнішньої арифметики)")
    print("=" * 78)
    print("Операції: + - * ^   |   максимум 4 параметри (x, y, z, o)")
    print("Кодування: n -> n паличок '|'; 0 -> ε; роздільник '#'")
    print("Значення: цілі, >= 0; обчислення <= 5 секунд.")
    print()

    while True:
        try:
            expr = input("Вираз (або 'q' для виходу): ").strip()
        except (EOFError, KeyboardInterrupt):
            print("\nЗавершення.")
            break
        if not expr:
            continue
        if expr.lower() in ('q', 'quit', 'exit', 'вихід'):
            print("Завершення.")
            break

        poly = parse_polynomial(expr)
        if poly is None:
            print("НЕВИЗНАЧЕНО (некоректний вираз або > 4 параметрів)\n")
            continue

        values = {}
        bad = False
        for v in get_vars(poly):
            try:
                raw = input(f"  {v} = ").strip()
            except (EOFError, KeyboardInterrupt):
                print("\nПерервано.")
                bad = True
                break
            try:
                val = int(raw)
            except ValueError:
                print("НЕВИЗНАЧЕНО (не ціле число)")
                bad = True
                break
            if val < 0:
                print("НЕВИЗНАЧЕНО (від'ємне значення)")
                bad = True
                break
            values[v] = val
        if bad:
            print()
            continue

        try:
            res = execute_with_timeout(solve, (expr, values), 5)
        except Exception as e:
            print(f"\nПомилка обчислення: {e}\n")
            continue

        if res == "TIMEOUT":
            print("\nЧас обчислення перевищив 5 секунд\nНЕВИЗНАЧЕНО\n")
            continue

        result, lines = res
        for line in lines:
            print(line)
        print()

        try:
            again = input("Ще раз? (y/n): ").strip().lower()
        except (EOFError, KeyboardInterrupt):
            print("\nЗавершення.")
            break
        if again not in ('y', 'yes', 'т', 'так'):
            print("Завершення.")
            break


if __name__ == "__main__":
    main()
