"""Standalone exact verification on shifted points (Python 3.10+ standard library).

Independently checks that S = ((1 + K(96)) \\ B) u A is 4-AP-free and satisfies a
strict reciprocal-sum lower bound exceeding the target rational, using only pure
arbitrary-precision Python integers and Fractions.

Prior benchmarks compared in output:
  - AIXIV_BENCHMARK (4.441002127480): Shlok Bendkule, simultaneous 13-cone
    self-similar surgery on Walker's base-55 Kempner set (aiXiv /
    l4rp7/formal-conjectures-proofs, December 2026).
  - TOOMASB_RECORD (4.441075091460076244364487357080): toomasb/erdos-169-records
    (commit 9d393393c4, December 2026), carry-automaton finite augmentation of
    Walker's base-55 Kempner set.
"""
from argparse import ArgumentParser
from fractions import Fraction
from math import comb
from pathlib import Path

# Walker's 21-digit base-55 alphabet (4-AP-free modulo 55; arXiv:2203.06045v2).
D = (0, 1, 2, 4, 5, 9, 10, 11, 14, 16, 17, 18, 21, 24, 30, 37, 39, 41, 42, 45, 47)
R = 55
H = R ** 2
M = H ** 2
DEPTH = 96
S = 10 ** 62

# Prior public f(4) lower-bound benchmarks (December 2026).
AIXIV_BENCHMARK = Fraction('4.441002127480')
TOOMASB_RECORD = Fraction('4.441075091460076244364487357080')
DEFAULT_TARGET = Fraction('4.441121944348')
ROOT = Path(__file__).resolve().parent


def require(p, msg):
    if not p:
        raise ValueError(msg)


def load(f):
    return [int(x) - 1 for x in Path(f).read_text().split()]


def digit_check():
    require(len(D) == len(set(D)) and 0 in D and min(D) >= 0 and max(D) < R, 'digit alphabet')
    for x in D:
        for d in range(1, R):
            require(any((x + i * d) % R not in D for i in [1, 2, 3]), 'cyclic 4-AP')


def domains(A, B):
    require(len(set(A)) == len(A) and len(set(B)) == len(B), 'duplicate')
    require(all(0 <= a < M // 3 for a in A) and all(0 <= b < M for b in B), 'range')
    lo = {R * i + j for i in D for j in D}
    base = {H * i + j for i in lo for j in lo}
    require(not base.intersection(A) and set(B) <= base, 'edit collision')
    return lo, base


def check_aps(A, B):
    digit_check()
    lo, base = domains(A, B)
    s = (base - set(B)) | set(A)
    require(len(s) == len(base) - len(B) + len(A), 'set cardinality')
    # Every AP with at least one exception and all its terms below M.
    # Split the difference mod H. Each low residue restricts its possible high digits.
    residues = {x % H for x in s}
    by_res = {}
    for x in s:
        by_res.setdefault(x % H, []).append(x)
    table = {}
    trials = 0
    for x in A:
        for p in range(4):
            k = (x % H, p)
            steps = [j - p for j in range(4) if j != p]
            if k not in table:
                table[k] = [r for r in range(H) if all((x + i * r) % H in residues for i in steps)]
            for r in table[k]:
                v = min(steps, key=lambda i: len(by_res[(x + i * r) % H]))
                for y in by_res[(x + v * r) % H]:
                    d, rem = divmod(y - x, v)
                    if rem or d <= 0 or d % H != r or x < p * d or x + (3 - p) * d >= M:
                        continue
                    trials += 1
                    require(any(x + i * d not in s for i in steps), f'bounded AP {(x - p * d + 1, d)}')
    # An AP that reaches M must start with its only exception x (since max(A) < M/3).
    # Write d = M*q + t with 0 <= t < M. Enumerate t modulo M for three base points.
    # The high parts satisfy (q + c0, 2*q + c1, 3*q + c2) in K(92)^3.
    # Because 0 in K(92) and K(92) is 4-AP-free:
    #   - c = (0, 0, 0) forces q = 0 (so x + 3*d = x + 3*t < M, already checked above);
    #   - c = (1, 2, 3) yields the impossible nontrivial 4-AP (0, q+1, 2*(q+1), 3*(q+1)) in K(92).
    tail = 0
    for x in A:
        for r in range(H):
            if any((x + i * r) % H not in lo for i in (1, 2, 3)):
                continue
            for y in lo:
                t = r + H * ((y - (x + r) // H) % H)
                if (x + 2 * t) % M not in base or (x + 3 * t) % M not in base:
                    continue
                tail += 1
                c = tuple((x + i * t) // M for i in (1, 2, 3))
                require(c in [(0, 0, 0), (1, 2, 3)], f'unknown carry {x + 1} {t} {c}')
    return trials, tail


def bounds(depth=DEPTH, degree=19):
    # For L+2 digits, leading pair u in [55, 3024]. Lower L digits X.
    # n = (u+1)*55^L - Y where Y = 55^L - 1 - X. All terms are nonnegative.
    # 1/n = sum Y^i/V^(i+1) + Y^(m+1)/(n*V^(m+1)), V = (u+1)*55^L.
    # n >= u*55^L and Y <= 55^L, so remainder <= 1/(55^L * u * (u+1)^(m+1)).
    roots = [R * a + b for a in D if a for b in D]
    lower = sum(S // (a + 1) for a in D)
    upper = lower + len(D)
    moments = [int(i == 0) for i in range(degree + 1)]
    weights = [
        [comb(i, j) * R ** j * sum((R - 1 - a) ** (i - j) for a in D) for j in range(i + 1)]
        for i in range(degree + 1)
    ]
    for L in range(depth - 1):
        block = R ** L
        for u in roots:
            v = (u + 1) * block
            numerator = 0
            for z in moments:
                numerator = numerator * v + z
            piece = S * numerator // v ** (degree + 1)
            lower += piece
            upper += piece + 2 + S * moments[0] // (block * u * (u + 1) ** (degree + 1))
        moments = [sum(w * z for w, z in zip(row, moments)) for row in weights]
    # Omitted levels start at depth+1 digits. Each has 20*21^L terms >= 55^L.
    upper += 1 + S * 20 * len(D) ** depth * R // ((R - len(D)) * R ** depth)
    return lower, upper


def edit(A, B):
    return sum(S // (x + 1) for x in A) - sum((S + x) // (x + 1) for x in B)


def decimal(z):
    return f'{z // S}.{z % S:062d}'


def check_bound(a, b, target):
    lo, hi = bounds()
    v = lo + edit(a, b)
    print('base interval', decimal(lo), decimal(hi))
    print('modified interval', decimal(v), decimal(hi + edit(a, b) + len(a) + len(b)))
    print(
        'strict above aiXiv benchmark', Fraction(v, S) > AIXIV_BENCHMARK,
        'strict above toomasb record', Fraction(v, S) > TOOMASB_RECORD,
    )
    require(Fraction(v, S) > target, 'lower bound')
    return v


def negative(a, b):
    controls = [
        ('duplicate', a + [a[0]], b, domains),
        ('duplicate', a, b + [b[0]], domains),
        ('range', a + [-1], b, domains),
        ('range', a, b + [M], domains),
        ('edit collision', a + [0], b, domains),
        ('edit collision', a, b + [3], domains),
        ('bounded AP', [3] + a, b, check_aps),
        ('bounded AP', [491], [], check_aps),
    ]
    for message, x, y, fn in controls:
        try:
            fn(x, y)
        except ValueError as exc:
            if not str(exc).startswith(message):
                raise
            print('rejected', exc)
        else:
            raise ValueError('accepted corruption ' + message)
    try:
        check_bound(a, b, Fraction(5))
    except ValueError as exc:
        require(str(exc) == 'lower bound', 'unexpected rejection')
        print('rejected false bound')
    else:
        raise ValueError('accepted false bound')


if __name__ == '__main__':
    p = ArgumentParser(description='Exact standalone verification of Erdős #169 f(4) record.')
    p.add_argument('additions', nargs='?', default=str(ROOT / 'greedyA.txt'))
    p.add_argument('deletions', nargs='?', default=str(ROOT / 'greedyB.txt'))
    p.add_argument('target', nargs='?', type=Fraction, default=DEFAULT_TARGET)
    p.add_argument('--negative', action='store_true', help='Also run negative corruption controls.')
    p.add_argument(
        '--self-test',
        action='store_true',
        help='Run digit check, domain check, and all negative corruption controls.',
    )
    o = p.parse_args()
    a, b = load(o.additions), load(o.deletions)
    if o.self_test:
        digit_check()
        domains(a, b)
        negative(a, b)
        print('SELF-TEST PASS (9/9 negative controls rejected)')
    else:
        print('edits', len(a), len(b), 'depth', DEPTH, 'cardinality', len(D) ** DEPTH + len(a) - len(b))
        print('finite and tail candidates', *check_aps(a, b))
        check_bound(a, b, o.target)
        if o.negative:
            negative(a, b)
        print('CHECK PASS')
