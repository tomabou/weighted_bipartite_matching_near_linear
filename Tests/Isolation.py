#!/usr/bin/env python3
"""Independent finite checks for the binary isolation argument.

Small graphs would use the quick branch of the actual program. To exercise
the other branch's combinatorics here, instantiate (1) and (1a) by exact
enumeration and a common tight price. This is a test, not a time estimate
and not the implementation of the dynamic data structure.
"""
from functools import cache
from itertools import permutations, product
from fractions import Fraction
from collections import Counter

stats = Counter()


@cache
def assignments(n):
    return [tuple(i*n + j for i, j in enumerate(p)) for p in permutations(range(n))]


def values(n, costs):
    return {p: sum(costs[e] for e in p)
            for p in assignments(n) if all(e in costs for e in p)}


def is_gradient(n, costs):
    """Solve p[2u] - p[2v+1] = c[uv] by propagating equalities."""
    adj = [[] for _ in range(2*n)]
    for e, c in costs.items():
        u, v = divmod(e, n)
        adj[2*u].append((2*v+1, -c))
        adj[2*v+1].append((2*u, c))
    price = {}
    for i in range(2*n):
        if i in price:
            continue
        price[i] = 0
        queue = [i]
        for u in queue:
            for v, d in adj[u]:
                if v in price:
                    if price[v] != price[u]+d:
                        return False
                else:
                    price[v] = price[u]+d
                    queue.append(v)
    return True


def reduce_tight(n, costs, optima):
    """Compute one tight graph. It may contain edges used by no optimum.

    For an optimal permutation, its inverse mate j -> k gives the
    inequalities P[i] <= P[k] + c[i,j] - c[k,j]. Bellman-Ford from an
    extra vertex of zero price computes feasible left prices. An optimum
    rules out negative cycles. Set the right prices by matched equalities.
    If costs are already gradients we retain every edge.
    """
    stats['reductions'] += 1
    if is_gradient(n, costs):
        live = frozenset(costs)
    else:
        p = [0]*n
        mate = {e % n: e // n for e in min(optima)}
        for _ in range(n):
            for e, c in costs.items():
                i, j = divmod(e, n)
                k = mate[j]
                p[i] = min(p[i], p[k]+c-costs[k*n+j])
        right = [p[mate[j]] - costs[mate[j]*n+j] for j in range(n)]
        slacks = {e: c - p[e//n] + right[e % n] for e, c in costs.items()}
        assert all(a >= 0 for a in slacks.values())
        live = frozenset(e for e, a in slacks.items() if not a)
    assert is_gradient(n, {e: costs[e] for e in live})
    assert {p for p in assignments(n) if live.issuperset(p)} == optima
    stats['graphs with unused tight edges'] += any(
        all(e not in p for p in optima) for e in live)
    return live


class Components:
    def __init__(self, n, forest):
        self.n = n
        self.up = list(range(2*n))
        self.size = [1]*(2*n)
        for e in forest:
            assert self.add(e)

    def find(self, x):
        steps = 0
        while self.up[x] != x:
            assert self.size[self.up[x]] >= 2*self.size[x]
            x = self.up[x]
            steps += 1
        assert steps <= self.n.bit_length()+1
        return x

    def endpoints(self, e):
        u, v = divmod(e, self.n)
        return self.find(2*u), self.find(2*v+1)

    def add(self, e):
        a, b = self.endpoints(e)
        if a == b:
            return False
        if self.size[a] < self.size[b]:
            a, b = b, a
        self.up[b] = a
        self.size[a] += self.size[b]
        return True


def peel(n, live):
    active = set(live)
    chosen = []
    while active:
        counts = Counter(e//n for e in active)
        k = next(u for u, d in counts.items() if d == 1)
        j = next(e % n for e in active if e//n == k)
        chosen.append(k*n+j)
        active = {e for e in active if e % n != j}
    assert len(chosen) == n
    return tuple(sorted(chosen))


@cache
def isolate(n, core, rest):
    """The complete non-redundant schedule on these instances.

    For d >= n² every nonempty bucket is a singleton already tested with
    d=n². For a>=d every bucket is empty. A repeated cost is a gradient
    on all later subgraphs, so reduce_tight above leaves them unchanged.
    As soon as the uncontracted union is a forest all tests are inert.
    """
    stats['isolation inputs'] += 1
    initial = core | rest
    valid = {p for p in assignments(n) if initial.issuperset(p)}
    assert valid
    level = 16
    assert len(initial)+2*n <= 2**level
    bound = 8*((2*(level+2))*(2*level)+2)**2
    assert n*n <= bound
    for _ in range(3*(level+1)):
        r = len(rest)
        if not r:
            break
        for d in range(1, n*n+1):
            for a in range(d):
                ones = {e for e in rest if e % d == a}
                if not ones:
                    continue
                costs = {e: int(e in ones) for e in sorted(core | rest)}
                totals = values(n, costs)
                best = min(totals.values())
                tight = reduce_tight(n, costs, {p for p, c in totals.items() if c == best})
                stats['deleted core edges'] += len(core - tight)
                core, rest = core & tight, rest & tight
        comp = Components(n, core)
        quotient = {e: comp.endpoints(e) for e in rest}
        assert all(a != b for a, b in quotient.values())
        active = {v for ends in quotient.values() for v in ends}
        assert len(rest) <= 2*len(active)
        accepted = {e for e in sorted(rest) if comp.add(e)}
        assert 2*len(accepted) >= len(active)
        core, rest = core | accepted, rest - accepted
        assert 4*len(rest) <= 3*r
        assert {p for p in assignments(n) if (core | rest).issuperset(p)}
    assert not rest
    Components(n, core)
    answer = peel(n, core)
    assert answer in valid
    assert [p for p in assignments(n) if core.issuperset(p)] == [answer]
    return answer


def check_objectives(n, costs):
    stats['weighted graphs'] += 1
    totals = values(n, costs)
    if not totals:
        return
    stats['feasible weighted graphs'] += 1
    opt = min(totals.values())
    winners = {p for p, c in totals.items() if c == opt}
    live = reduce_tight(n, costs, winners)
    assert isolate(n, frozenset(), live) in winners


def check_splits(n):
    # Enumerate the three states absent, forest, unprocessed. This also
    # exercises deletions of previously accepted edges during a later pass.
    for digits in product(range(3), repeat=n*n):
        core = frozenset(e for e, d in enumerate(digits) if d == 1)
        rest = frozenset(e for e, d in enumerate(digits) if d == 2)
        if not any((core | rest).issuperset(p) for p in assignments(n)):
            continue
        test = Components(n, ())
        if all(test.add(e) for e in core):
            stats['feasible splits with forest'] += 1
            isolate(n, core, rest)


def main():
    for n in range(4):
        for weights in product((None, -1, 0, 1), repeat=n*n):
            check_objectives(n, {e: c for e, c in enumerate(weights) if c is not None})
        check_splits(n)
    for n in (4, 5, 6):
        for run in range(5):
            costs = {e: (e//n-e % n) * 2**320 +
                     Fraction((e*(e//n+3)) % (run+1), 3**149)
                     for e in range(n*n)}
            check_objectives(n, costs)
    assert stats['deleted core edges'] and stats['graphs with unused tight edges']
    print('Independent checks of binary isolation on small feasible graphs passed.')
    for name, v in stats.items():
        print(f'{name} = {v}')


if __name__ == '__main__':
    main()
