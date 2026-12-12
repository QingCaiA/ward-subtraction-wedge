"""Finite cross-check using the first collision of states, independent of Lean."""
import argparse
from itertools import combinations


def check(value, context):
    if not value:
        raise ValueError(context)


def observe(a, b, c, minimum):
    # No proposed period or start enters this computation.
    g = bytearray()
    o = bytearray()
    results = [None, None]
    tables = [{}, {}]
    while None in results or len(g) < minimum:
        n = len(g)
        opts = {g[n-j] for j in (a, b, c) if j <= n}
        g.append(next(i for i in range(4) if i not in opts))
        o.append(int(all(o[n-j] == 0 for j in (a, b, c) if j <= n)))
        check(o[n] == (g[n] == 0), (a, b, c, n))
        if len(g) >= c:
            start = len(g) - c
            for i, word in enumerate((g, o)):
                if results[i] is None:
                    state = bytes(word[start:])
                    prev = tables[i].setdefault(state, start)
                    if prev != start:
                        results[i] = (prev, start-prev, len(g))
    return results, o


def sweep(limit):
    total = short = 0
    best = [-1] * 4
    ties = [set() for _ in best]
    for c in range(1, limit+1):
        for a, b in combinations(range(1, c), 2):
            x, gap = b-2*a, c-b
            k, r = divmod(b-a, gap)
            if not (0 < 2*x < gap and 2 <= k and r <= x):
                continue
            total += 1
            p, h = b-a, a+c
            if r:
                sg, out = k*h+b+r, k*h-p+x+r
            else:
                sg = (k-1)*h+gap
                out = sg-a
            result, losses = observe(a, b, c, (k+1)*h)
            expected = [(q, h, q+h+c) for q in (sg, out)]
            check(result == expected, (a, b, c, result, expected))
            i = (k-1)*h
            mismatches = [j for j in range(h) if losses[i+j] != losses[i+h+j]]
            check(mismatches == list(range(r))+list(range(c, c+r)), (a, b, c, mismatches))
            short += int(r == 1)
            for j, value in enumerate((sg, out, sg+h+c, out+h+c)):
                if value > best[j]:
                    best[j], ties[j] = value, set()
                if value == best[j]:
                    ties[j].add((a, b, c))
        if c >= 14:
            k = (c-2)//6
            r = int(c >= 6*k+4)
            winner = (3*k+r-1, 6*k+2*r-1, 6*k+2*r+2)
            winners = [{winner} for _ in best]
            if c == 21:
                winners = [{(8, 17, 21)} for _ in best]
                winners[1].add((8, 17, 20))
            check(ties == winners, (c, ties, winners))
            if c in (14, 20, 21, 22, 26, limit):
                print(f"N={c} | maxima G O endG endO = {best} | joint winner {sorted(ties[0])}")
    print(f"PASS c <= {limit} | {total} triples | {short} with remainder 1")
    print("Finite regression only. No result of this script is imported into Lean.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=128)
    sweep(parser.parse_args().limit)
