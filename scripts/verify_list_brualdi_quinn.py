#!/usr/bin/env python3
"""Exact finite checks for list strong edge coloring of bipartite graphs.

Run with Python 3.8 or later. The optional output path receives the same
deterministic JSON summary as standard output. Integers encode finite sets
by bit masks. All probabilities, simplex pivots and objectives are rational.
"""

import argparse
import json
import math
import random
from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path

SEED = 26121002
pop = getattr(int, "bit_count", lambda mask: bin(mask).count("1"))


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def mask_of(items):
    result = 0
    for x in items:
        result |= 1 << x
    return result


class Graph:
    """A finite simple graph with vertex, incidence and edge-conflict masks."""

    def __init__(self, n, edges):
        self.n = n
        self.edges = sorted({tuple(sorted(pair)) for pair in edges})
        self.index = {pair: i for i, pair in enumerate(self.edges)}
        self.m = len(self.edges)
        self.all = (1 << self.m) - 1
        self.adj = [0] * n
        self.inc = [0] * n
        for i, (u, v) in enumerate(self.edges):
            assert 0 <= u < v < n
            self.adj[u] |= 1 << v
            self.adj[v] |= 1 << u
            self.inc[u] |= 1 << i
            self.inc[v] |= 1 << i
        self.closed = []
        for u, v in self.edges:
            block = 0
            for x in bits(self.adj[u] | self.adj[v]):
                block |= self.inc[x]
            self.closed.append(block)
        self.parts = self.bipartition()

    def bipartition(self):
        side = [-1] * self.n
        for root in range(self.n):
            if side[root] != -1:
                continue
            side[root] = 0
            queue = deque([root])
            while queue:
                x = queue.popleft()
                for y in bits(self.adj[x]):
                    if side[y] == -1:
                        side[y] = 1 - side[x]
                        queue.append(y)
                    elif side[y] == side[x]:
                        return None
        return tuple(tuple(v for v in range(self.n) if side[v] == s) for s in (0, 1))

    def eid(self, u, v):
        return self.index[tuple(sorted((u, v)))]


def cycle(n):
    return Graph(n, ((i, (i + 1) % n) for i in range(n)))


def expand(g, sizes):
    bags, start = [], 0
    for size in sizes:
        bags.append(range(start, start + size))
        start += size
    return Graph(start, ((a, b) for u, v in g.edges for a in bags[u] for b in bags[v]))


def blow(g, k):
    return expand(g, [k] * g.n)


def plane(q):
    points = [(1, i, j) for i, j in product(range(q), repeat=2)]
    points += [(0, 1, i) for i in range(q)] + [(0, 0, 1)]
    n = len(points)
    g = Graph(
        2 * n,
        (
            (i, n + j)
            for i, x in enumerate(points)
            for j, y in enumerate(points)
            if sum(a * b for a, b in zip(x, y)) % q == 0
        ),
    )
    assert all(pop(nbr) == q + 1 for nbr in g.adj)
    assert all(pop(g.adj[i] & g.adj[j]) == 1 for i, j in combinations(range(n), 2))
    return g


def plane4():
    triples = [(1, i, j) for i, j in product(range(4), repeat=2)]
    triples += [(0, 1, i) for i in range(4)] + [(0, 0, 1)]

    def mul(i, j):
        twice = (i << 1) ^ (7 if i & 2 else 0)
        return (i if j & 1 else 0) ^ (twice if j & 2 else 0)

    edges = [
        (i, 21 + j)
        for i, (a, b, c) in enumerate(triples)
        for j, (x, y, z) in enumerate(triples)
        if mul(a, x) ^ mul(b, y) ^ mul(c, z) == 0
    ]
    g = Graph(42, edges)
    assert all(pop(s) == 5 for s in g.adj)
    assert all(pop(g.adj[i] & g.adj[j]) == 1 for i, j in combinations(range(21), 2))
    return g


def incidence(rows, nright):
    return Graph(
        len(rows) + nright,
        ((i, len(rows) + j) for i, row in enumerate(rows) for j in row),
    )


def crown(n):
    return incidence([[j for j in range(n) if i != j] for i in range(n)], n)


def covering_lp(demand, singleton, price):
    """Solve the rational covering LP by dual simplex and column generation.

    The initial cuts represent singleton columns. Add a violated column
    from the price oracle, and pivot until the restricted dual is feasible.
    At termination the slack multipliers give the cover. Check its demands,
    the global price bound and equality of the two objectives.
    """
    n = len(demand)
    cuts = [
        tuple(p if i == j else 0 for j in range(n)) for i, p in enumerate(singleton)
    ]
    basic, nonbasic = list(range(n)), list(range(n, 2 * n))
    rhs = [F(1, p) for p in singleton]
    table = [[rhs[i] if i == j else 0 for j in range(n)] for i in range(n)]
    reduced = [rhs[i] * demand[i] for i in range(n)]
    while True:
        bad = [i for i, h in enumerate(rhs) if h < 0]
        if bad:
            i = min(bad, key=basic.__getitem__)
            row = table[i]
            j = min(
                (s for s in range(n) if row[s] < 0),
                key=lambda s: (reduced[s] / -row[s], nonbasic[s]),
            )
            inv = F(1, row[j])
            rhs[i] *= inv
            new = [a * inv for a in row]
            new[j] = inv
            for k, other in enumerate(table):
                if k != i and other[j]:
                    mul = other[j]
                    rhs[k] -= mul * rhs[i]
                    other[j] = 0
                    table[k] = [a - mul * b for a, b in zip(other, new)]
            mul = reduced[j]
            reduced[j] = 0
            reduced = [a - mul * b for a, b in zip(reduced, new)]
            table[i] = new
            basic[i], nonbasic[j] = nonbasic[j], basic[i]
            continue
        w = [F(0)] * n
        for i, h in zip(basic, rhs):
            if i < n:
                w[i] = h
        col = tuple(price(w))
        value = sum(a * b for a, b in zip(w, col))
        if value <= 1:
            mass = [F(0)] * len(cuts)
            for i, h in zip(nonbasic, reduced):
                if i >= n:
                    mass[i - n] = h
            assert min(mass) >= 0 and min(w) >= 0
            assert all(
                sum(h * r[i] for h, r in zip(mass, cuts)) >= d
                for i, d in enumerate(demand)
            )
            objective = sum(x * y for x, y in zip(demand, w))
            assert sum(mass) == objective
            return objective, w
        assert col not in cuts
        row = [col[i] if i < n else 0 for i in nonbasic]
        for i, oldrow in zip(basic, table):
            if i < n and col[i]:
                row = [a - col[i] * b for a, b in zip(row, oldrow)]
        basic.append(n + len(cuts))
        rhs.append(1 - value)
        table.append(row)
        cuts.append(col)


class PrivateStars:
    """Private leaves and maximum-price columns in a bipartite host."""

    def __init__(self, g, left=None):
        self.g = g
        if left is None:
            first, second = g.parts
            first_max = max(pop(g.adj[x]) for x in first)
            second_max = max(pop(g.adj[y]) for y in second)
            left = first if first_max >= second_max else second
        self.left = tuple(left)
        self.right = tuple(sorted(set(range(g.n)) - set(self.left)))
        self.a = max(pop(g.adj[x]) for x in self.left)
        self.b = max(pop(g.adj[y]) for y in self.right)
        self.product = self.a * self.b
        self.neighbors = [g.adj[x] for x in self.left]
        self.indices = {x: i for i, x in enumerate(self.left)}
        self.ids = [{y: g.eid(x, y) for y in bits(g.adj[x])} for x in self.left]

    def private(self, active):
        once = twice = 0
        for i in bits(active):
            row = self.neighbors[i]
            twice |= once & row
            once |= row
        return [(i, self.neighbors[i] & ~twice) for i in bits(active)]

    def rows(self, active, support):
        return tuple(
            tuple(e for y in bits(row) for e in [self.ids[i][y]] if (support >> e) & 1)
            for i, row in self.private(active)
        )

    def optimum(self, k, support=None, transitive=False):
        g = self.g
        support = g.all if support is None else support
        if transitive:
            # Only invoked for a proved flag-transitive action preserving the support.
            mx = max(
                sum(min(k, pop(row)) for _, row in self.private(s))
                for s in range(1 << len(self.left))
            )
            assert support == g.all
            return F(g.m * k, self.product * mx)
        ids = list(bits(support))
        index = {e: i for i, e in enumerate(ids)}
        patterns = set()
        live_centres = [i for i, x in enumerate(self.left) if g.inc[x] & support]
        for subset in range(1 << len(live_centres)):
            s = mask_of(live_centres[j] for j in bits(subset))
            rows = self.rows(s, support)
            patterns.add(tuple(tuple(index[e] for e in row) for row in rows if row))

        # Integral top-k pricing, in units of 1/k.
        def price(w):
            best, chosen = -1, ()
            for pattern in sorted_patterns:
                edges = tuple(
                    e
                    for row in pattern
                    for e in sorted(row, key=w.__getitem__, reverse=True)[:k]
                )
                val = sum(w[e] for e in edges)
                if val > best:
                    best, chosen = val, edges
            # Check the winning column independently against ambient edge conflicts.
            actual = mask_of(ids[i] for i in chosen)
            for center in self.left:
                star = actual & g.inc[center]
                assert pop(star) <= k
                assert all((g.closed[e] & (actual ^ star)) == 0 for e in bits(star))
            result = [0] * len(ids)
            for e in chosen:
                result[e] = 1
            return result

        sorted_patterns = sorted(patterns)
        opt, _ = covering_lp([1] * len(ids), [1] * len(ids), price)
        return opt * k / self.product

    def equal_shares(self, active, k):
        shares = {}
        for i, ys in self.private(active):
            count = pop(ys)
            for y in bits(ys):
                shares[self.ids[i][y]] = F(1, max(count, k))
        return shares


def neighborhood(mask, adj):
    out = mask
    for i in bits(mask):
        out |= adj[i]
    return out


def reach(i, ground, adj, length):
    seen = 1 << i
    for _ in range(length):
        new = neighborhood(seen, adj) & ground
        if new == seen:
            break
        seen = new
    return seen


def heavy_graph(h, threshold):
    return [
        mask_of(
            j
            for j, other in enumerate(h.neighbors)
            if i != j and pop(row & other) >= threshold
        )
        for i, row in enumerate(h.neighbors)
    ]


def verify_component_law():
    """Check joint masses of every revelation and component, before division by its probability."""
    total = coefficient_count = 0
    p = F(1, 3)
    for n in range(1, 6):
        ground = (1 << n) - 1
        pairs = list(combinations(range(n), 2))
        for hmask in range(1 << len(pairs)):
            adj = [0] * n
            for j in bits(hmask):
                x, y = pairs[j]
                adj[x] |= 1 << y
                adj[y] |= 1 << x
            lhs, rhs = Counter(), Counter()
            left_coefficients, right_coefficients = Counter(), Counter()
            for active in range(1, ground + 1):
                mass = p ** pop(active) * (1 - p) ** (n - pop(active))
                free_count = pop(ground & ~neighborhood(active, adj))
                r = (1 - p) ** -free_count
                for i in bits(active):
                    comp = reach(i, active, adj, n)
                    key = (i, active & adj[i], comp)
                    rhs[key] += mass
                    right_coefficients[key, pop(active)] += 1
                    if comp == active:
                        lhs[key] += r * mass
                        # Expand the missing factors using (p + (1 - p))^free_count.
                        # The coefficient at j counts configurations with j marks.
                        for extra in range(free_count + 1):
                            left_coefficients[key, pop(active) + extra] += math.comb(
                                free_count, extra
                            )
            assert lhs == rhs and left_coefficients == right_coefficients
            total += len(lhs)
            coefficient_count += len(left_coefficients)
    assert total == 47763
    return total, coefficient_count


def packet_state(h, heavy, active, p, k, size_cap, ball_cap, load_cap):
    layout = {}
    loads = [F(0)] * len(h.left)
    for y in h.right:
        T = mask_of(h.indices[x] for x in bits(h.g.adj[y]))
        S = T & active
        if not S or reach(next(bits(S)), S, heavy, len(h.left)) != S:
            continue
        r = (1 - p) ** -pop(T & ~neighborhood(S, heavy))
        for i in bits(S):
            loads[i] += r
        if pop(S) <= size_cap:
            layout.setdefault(S, []).append((y, r))
    good = mask_of(
        i
        for i in bits(active)
        if loads[i] <= load_cap and pop(reach(i, active, heavy, size_cap)) <= ball_cap
    )
    groups = {}
    adj = [0] * len(h.left)
    degrees = [0] * len(h.left)
    for S, leaves in layout.items():
        T = good & S
        if not T:
            continue
        count = max(
            math.ceil(sum(r for _, r in leaves) / k),
            math.ceil(max(r for _, r in leaves)),
        )
        groups[S] = (T, count, leaves)
        for i in bits(T):
            degrees[i] += count
            adj[i] |= T & ~(1 << i)
    return loads, good, groups, adj, degrees


def any_path(i, length, adj, rank):
    return not length or any(
        rank[j] < rank[i] and any_path(j, length - 1, adj, rank) for j in bits(adj[i])
    )


def local_slots(focal, cutoff, neighbors, ranks, incident_groups, slot_orders):
    """Return the earlier cone's injections, or None on a length-cutoff descent."""
    cone = {focal}
    frontier = {focal}
    for _ in range(cutoff):
        frontier = {
            u for v in frontier for u in bits(neighbors[v]) if ranks[u] < ranks[v]
        }
        if not frontier:
            break
        cone.update(frontier)
    if frontier:
        return None

    assignments = {}
    for center in sorted(cone, key=ranks.__getitem__):
        groups = incident_groups[center]
        forbidden = {
            assignments[sig, token]
            for sig, _, count in groups
            for token in range(count)
            if (sig, token) in assignments
        }
        free = [slot for slot in slot_orders[center] if slot not in forbidden]
        for sig, competitors, count in groups:
            if min(bits(competitors), key=ranks.__getitem__) == center:
                for token in range(count):
                    assignments[sig, token] = free.pop()
    return assignments


def verify_small_packets():
    rng = random.Random(SEED + 111)
    p = F(1, 3)
    counts = Counter()
    hosts = {}
    for name, g in [
        ("half", incidence([range(i + 1) for i in range(4)], 4)),
        ("crown", crown(4)),
        ("cycle", cycle(8)),
        ("pendant", incidence([range(5)] * 3 + [[0]], 5)),
        (
            "mixed",
            incidence([[0, 1, 2, 3], [0, 1, 2, 4], [1, 3, 5], [2, 3, 4], [0, 4, 5]], 6),
        ),
    ]:
        h = PrivateStars(g)
        n = len(h.left)
        heavy = heavy_graph(h, 2)
        M = (1 - p) ** -h.b
        k, size_cap, ball_cap, cutoff = 2, 3, 4, 2
        basis = range(1 << n)
        load_cap = h.a - 1 if name == "half" else h.a + 1
        states = {
            s: packet_state(h, heavy, s, p, k, size_cap, ball_cap, load_cap)
            for s in basis
        }
        d0 = max(max(state[4]) for state in states.values())
        loads_data = {}
        means = [F(0)] * g.m
        bound = [F(0)] * g.m
        for active in basis:
            mass = p ** pop(active) * (1 - p) ** (n - pop(active))
            loads, good, groups, adj, _ = states[active]
            for i in bits(active):
                key = i, active & heavy[i]
                z = loads_data.setdefault(key, [F(0)] * 3)
                for j, x in enumerate((1, loads[i], loads[i] ** 2)):
                    z[j] += mass * x
            for S, (T, count, leaves) in groups.items():
                assert all(
                    (g.adj[y] & mask_of(h.left[j] for j in bits(good)))
                    == mask_of(h.left[j] for j in bits(T))
                    for y, _ in leaves
                )
                counts["partly deleted groups"] += T != S
                counts["weighted singleton packets"] += len(leaves) == 1 and count > 1
            incident_groups = {
                center: [
                    (sig, competitors, count)
                    for sig, (competitors, count, _) in groups.items()
                    if competitors & (1 << center)
                ]
                for center in bits(good)
            }
            rank_orders = list(permutations(bits(good)))
            for order in rank_orders:
                rank = {i: j for j, i in enumerate(order)}
                level = {}
                for i in order:
                    level[i] = 1 + max(
                        (level[j] for j in bits(adj[i]) if rank[j] < rank[i]),
                        default=-1,
                    )
                counts["path suppressions"] += sum(v >= cutoff for v in level.values())
                permutations_by_centre = {i: rng.sample(range(d0), d0) for i in order}
                assigned = {}
                slots = [{} for _ in range(d0)]
                order_mass = mass / len(rank_orders)
                expected = [F(0)] * g.m
                for i in order:
                    used = {
                        slot for (S, token), slot in assigned.items() if S & (1 << i)
                    }
                    free = [v for v in permutations_by_centre[i] if v not in used]
                    for S, (T, count, leaves) in groups.items():
                        if (
                            not (T & (1 << i))
                            or min(bits(T), key=rank.__getitem__) != i
                        ):
                            continue
                        assert len(free) >= count
                        for token in range(count):
                            slot = free.pop()
                            assigned[S, token] = slot
                            if level[i] < cutoff:
                                for y, r in leaves:
                                    e = h.ids[i][y]
                                    slots[slot][e] = r / (k * count)
                        if level[i] < cutoff:
                            for y, r in leaves:
                                expected[h.ids[i][y]] += r / (k * d0)
                for focal in order:
                    local = local_slots(
                        focal,
                        cutoff,
                        adj,
                        rank,
                        incident_groups,
                        permutations_by_centre,
                    )
                    assert (local is None) == (level[focal] >= cutoff)
                    if local is None:
                        continue
                    assert all(assigned[token] == slot for token, slot in local.items())
                    assert all(
                        (sig, j) in local
                        for sig, rivals, count in incident_groups[focal]
                        if min(bits(rivals), key=rank.__getitem__) == focal
                        for j in range(count)
                    )
                    counts["local replays"] += 1
                actual = [F(0)] * g.m
                for entries in slots:
                    support = mask_of(entries)
                    assert all(0 < v <= F(1, k) for v in entries.values())
                    for i in bits(good):
                        star = support & g.inc[h.left[i]]
                        assert sum(entries[e] for e in bits(star)) <= 1
                        assert all(
                            not (g.closed[e] & (support ^ star)) for e in bits(star)
                        )
                    for e, share in entries.items():
                        actual[e] += share / d0
                assert actual == expected
                for e, val in enumerate(actual):
                    means[e] += order_mass * val
                counts["orders"] += 1
            # Per-edge lower bound before path truncation minus its exact joint bad-rank allowance.
            for S, (T, count, leaves) in groups.items():
                for i in bits(T):
                    path_prob = sum(
                        any_path(i, cutoff, adj, {j: v for v, j in enumerate(order)})
                        for order in rank_orders
                    ) / F(len(rank_orders))
                    for y, r in leaves:
                        bound[h.ids[i][y]] += (
                            mass * r * (F(1, pop(S)) - path_prob) / (k * d0)
                        )
        for (i, _), (mass, first, second) in loads_data.items():
            assert first / mass == pop(h.neighbors[i])
            variance = second / mass - (first / mass) ** 2
            oscillation = sum(
                pop(h.neighbors[i] & row) ** 2
                for j, row in enumerate(h.neighbors)
                if j != i and not (heavy[i] & (1 << j))
            )
            assert variance <= p * (1 - p) * M * M * oscillation
        assert all(x >= y for x, y in zip(means, bound))
        hosts[name] = {"slots": d0, "minimum_mean": str(min(means))}
    assert counts["orders"] == 459 and counts["local replays"] == 1119
    assert (
        min(
            counts[k]
            for k in (
                "partly deleted groups",
                "weighted singleton packets",
                "path suppressions",
            )
        )
        > 0
    )
    return {"hosts": hosts, "counts": dict(counts)}


def verify_large_packet():
    # Two large distinct flag types, plus rare crossing pairs and triples. Count twins symbolically.
    n = 6
    p = F(3, 4)
    k = 128
    multiplicity = {7: 65536, 56: 65536}
    for subset in combinations(range(n), 2):
        t = mask_of(subset)
        if t & 7 and t & 56:
            multiplicity[t] = 1
    for subset in combinations(range(n), 3):
        t = mask_of(subset)
        if t & 7 and t & 56:
            multiplicity[t] = 1
    a = max(sum(f for t, f in multiplicity.items() if t & (1 << i)) for i in range(n))
    b = max(map(pop, multiplicity))
    heavy = [
        mask_of(
            j
            for j in range(n)
            if i != j
            and sum(f for t, f in multiplicity.items() if (t >> i) & (t >> j) & 1)
            >= F(a, 8)
        )
        for i in range(n)
    ]
    states = []
    d0 = 0
    for U in range(1 << n):
        grouped = {}
        for t, f in multiplicity.items():
            S = U & t
            if S and reach(next(bits(S)), S, heavy, n) == S:
                r = (1 - p) ** -pop(t & ~neighborhood(S, heavy))
                grouped.setdefault(S, []).append((t, f, r))
        degrees = [0] * n
        for S, items in grouped.items():
            count = max(
                math.ceil(sum(f * r for _, f, r in items) / k),
                math.ceil(max(r for _, _, r in items)),
            )
            for i in bits(S):
                degrees[i] += count
            assert max(r for _, _, r in items) / (k * count) <= F(1, k)
            assert sum(f * r for _, f, r in items) / (k * count) <= 1
        d0 = max(d0, max(degrees))
        states.append((p ** pop(U) * (1 - p) ** (n - pop(U)), grouped))
    means = Counter()
    for mass, grouped in states:
        for S, items in grouped.items():
            for t, f, r in items:
                for i in bits(S):
                    means[i, t] += mass * r / (k * d0 * pop(S))
    assert len(means) == sum(map(pop, multiplicity))
    least = min(means.values()) * a * b
    assert (a, b, k, d0, least) == (65548, 3, 128, 536, F(1032381, 1097728))
    return {
        "a": a,
        "b": b,
        "K": k,
        "slots": d0,
        "minimum_scaled_mean": str(least),
        "samples": len(states),
    }


def plane_packing(h, k):
    """Enumerate point sets with two fixed tangencies, using projective triangle transitivity."""
    x, z = h.left[:2]
    u = next(bits(h.g.adj[x] & ~h.g.adj[z]))
    v = next(bits(h.g.adj[z] & ~h.g.adj[x]))
    free = mask_of(h.left) & ~(h.g.adj[u] | h.g.adj[v])
    rows = [h.g.adj[i] for i in bits(free)]
    chosen = [h.g.adj[x], h.g.adj[z]]
    best = k

    def visit(j, covered, once):
        nonlocal best
        if pop(once) > best:
            best = max(best, sum(min(k, pop(row & once)) for row in chosen))
        for i in range(j, len(rows)):
            row = rows[i]
            chosen.append(row)
            visit(i + 1, covered | row, (once & ~row) | (row & ~covered))
            chosen.pop()

    visit(0, chosen[0] | chosen[1], chosen[0] ^ chosen[1])
    return best


def check_hall_assignment(g, h, eligible):
    chosen = {}

    def assign(edge, seen, owners):
        for color in eligible[edge]:
            if color in seen:
                continue
            seen.add(color)
            if color not in owners or assign(owners[color], seen, owners):
                owners[color] = edge
                return True
        return False

    for x in h.left:
        owners = {}
        assert all(assign(e, set(), owners) for e in bits(g.inc[x]))
        for c, e in owners.items():
            chosen[e] = c
    assert len(chosen) == g.m
    assert all(
        chosen[e] in eligible[e]
        and all(chosen[f] != chosen[e] for f in bits(g.closed[e] ^ (1 << e)))
        for e in chosen
    )


def hall_examples():
    data = {}
    rng = random.Random(SEED + 917)
    for name, g in [
        ("C6[I2]", blow(cycle(6), 2)),
        ("PG2", plane(2)),
        ("crown", crown(5)),
    ]:
        h = PrivateStars(g)
        sums = [F(0)] * g.m
        eligible = [[] for _ in g.edges]
        for c in range(500):
            active = mask_of(i for i in range(len(h.left)) if rng.randrange(h.b) == 0)
            shares = h.equal_shares(active, 2)
            for e, v in shares.items():
                if (e + c) % 7 and rng.randrange(4):
                    sums[e] += v
                    eligible[e].append(c)
        assert min(sums) >= 1
        check_hall_assignment(g, h, eligible)
        data[name] = {"colored_edges": g.m, "minimum_coverage": str(min(sums))}
    return data


def packet_lists():
    """Independent packet copies for actual names, deterministic heterogeneous lists, integral SDRs."""
    g = incidence([[0, 1, 2, 3], [0, 1, 2, 4], [1, 3, 5], [2, 3, 4], [0, 4, 5]], 6)
    h = PrivateStars(g, range(5))
    n = len(h.left)
    rng = random.Random(SEED + 1031)
    k, p = 2, F(1, 2)
    heavy = heavy_graph(h, 2)
    states = [packet_state(h, heavy, s, p, k, n, n, 100) for s in range(1 << n)]
    d0 = max(max(state[4]) for state in states)
    lists = [[] for _ in g.edges]
    cover = [F(0)] * g.m
    for name in range(400):
        active = rng.randrange(1 << n)
        _, good, groups, _, _ = states[active]
        order = list(bits(good))
        rng.shuffle(order)
        ranks = {i: j for j, i in enumerate(order)}
        assigned = {}
        positive = {}
        for i in order:
            forbidden = {slot for (S, token), slot in assigned.items() if S & (1 << i)}
            free = sorted(set(range(d0)) - forbidden)
            rng.shuffle(free)
            for S, (T, count, leaves) in groups.items():
                if min(bits(T), key=ranks.__getitem__) != i:
                    continue
                for token in range(count):
                    slot = free.pop()
                    assigned[S, token] = slot
                    if slot == 0:
                        for y, r in leaves:
                            positive[h.ids[i][y]] = r / (k * count)
        support = mask_of(positive)
        for i in bits(good):
            star = support & g.inc[h.left[i]]
            assert sum(positive[e] for e in bits(star)) <= 1
            assert all(not (g.closed[e] & (support ^ star)) for e in bits(star))
        for e, share in positive.items():
            assert share <= F(1, k)
            if (name + 3 * e) % 5:
                lists[e].append(name)
                cover[e] += share
    assert min(cover) >= 1
    check_hall_assignment(g, h, lists)
    assert g.m == 17 and min(cover) == F(85, 12)
    assert all(
        sum((name + 3 * edge) % 5 != 0 for name in range(400)) == 320
        for edge in range(g.m)
    )
    return {
        "colored_edges": g.m,
        "names": 400,
        "list_size": 320,
        "minimum_coverage": str(min(cover)),
    }


def maximal_hosts():
    """Enumerate saturated hosts with a >= b, a >= 4 and |A| > b."""
    by_order = Counter()
    witnesses = []
    ordinal = 0
    for order in range(6, 11):
        for left in range(2, order - 3):
            right = order - left
            full = (1 << left) - 1
            images = [
                [mask_of(perm[i] for i in bits(mask)) for mask in range(full + 1)]
                for perm in permutations(range(left))
            ]
            seen = set()
            if right == 4:
                # a = 4, so every deficient center and every saturated center
                # would meet an undersized column. Such a column would have
                # size |A| > b. Consequently all columns have the same size.
                candidates = (
                    cols
                    for b in range(1, min(right + 1, left))
                    for cols in combinations_with_replacement(
                        [s for s in range(1, full) if pop(s) == b], right
                    )
                )
            else:
                candidates = combinations_with_replacement(range(1, full), right)
            for cols in candidates:
                if cols in seen:
                    continue
                b = max(map(pop, cols))
                degrees = [sum((s >> i) & 1 for s in cols) for i in range(left)]
                a = max(degrees)
                if a < max(4, b) or min(degrees) == 0:
                    continue
                deficient = mask_of(i for i, degree in enumerate(degrees) if degree < a)
                if any(pop(s) < b and deficient & ~s for s in cols):
                    continue
                seen.update(tuple(sorted(image[s] for s in cols)) for image in images)
                rows = [
                    [j for j, col in enumerate(cols) if (col >> i) & 1]
                    for i in range(left)
                ]
                host = PrivateStars(incidence(rows, right), range(left))
                cost = host.optimum(a // 2)
                ordinal += 1
                by_order[order] += 1
                if cost > 1:
                    record = {
                        "order": order,
                        "left": left,
                        "right": right,
                        "a": a,
                        "b": b,
                        "K": a // 2,
                        "cost": str(cost),
                        "ordinal": ordinal,
                    }
                    witnesses.append(record)
                    if len(witnesses) == 1:
                        assert (left, right, a, b, cost) == (5, 5, 4, 4, F(5, 4))
                        assert sorted(full ^ s for s in cols) == [1, 2, 4, 8, 16]
    assert sum(by_order[n] for n in range(10)) == 55
    assert dict(by_order) == {7: 3, 8: 11, 9: 41, 10: 122}
    assert len(witnesses) == 1 and witnesses[0]["ordinal"] == 159
    return {
        "by_order": dict(sorted(by_order.items())),
        "total": ordinal,
        "before_order_ten": sum(by_order[n] for n in range(10)),
        "through_first_obstruction": witnesses[0]["ordinal"],
        "obstructions": witnesses,
    }


def crown_certificates():
    graph = crown(5)
    host = PrivateStars(graph)
    sole = graph.eid(0, 6)
    reverse = graph.eid(1, 5)
    support = (graph.all & ~graph.inc[0] & ~(1 << reverse)) | (1 << sole)
    full_cost = host.optimum(2)
    support_cost = host.optimum(2, support)
    deleted_cost = PrivateStars(Graph(10, graph.edges[1:])).optimum(2)
    assert (full_cost, pop(support), support_cost, deleted_cost) == (
        F(5, 4),
        16,
        F(17, 16),
        1,
    )
    # All row-size profiles. A singleton costs two in share units and a
    # larger row of size d costs d by averaging its pairs.
    for sizes in product(range(5), repeat=5):
        if sum(sizes) <= 15:
            assert sum(sizes) + sizes.count(1) <= 16
    trials = 0
    for r in range(3, 7):
        for m in (1, 2):
            h = PrivateStars(blow(crown(r), m))
            profiles = [
                [pop(row) for _, row in h.private(s)] for s in range(1 << (r * m))
            ]
            for k in range(1, (r - 1) * m + 1):
                units = max(sum(min(k, count) for count in row) for row in profiles)
                cost = F(h.g.m * k, h.product * units)
                assert cost == F(r, r - 1) / max(1, 2 * min(F(1), F(m, k)))
                trials += 1
    return {
        "full_cost": str(full_cost),
        "support_edges": pop(support),
        "support_cost": str(support_cost),
        "deleted_host_edge_cost": str(deleted_cost),
        "formula_instances": trials,
    }


def plane_certificates():
    results = {}
    for q, expected_units, sparse_cost in [
        (2, 6, F(4, 9)),
        (3, 8, F(1, 4)),
        (4, 14, F(1, 5)),
        (5, 18, F(1, 6)),
    ]:
        h = PrivateStars(plane4() if q == 4 else plane(q))
        units = plane_packing(h, 2)
        assert units == expected_units
        cost = F(2 * h.g.m, h.product * units)
        if q <= 3:
            assert h.optimum(2, transitive=True) == cost
        support = h.g.inc[h.left[0]] | mask_of(
            next(bits(h.g.inc[x])) for x in h.left[1:4]
        )
        assert h.optimum(2, support) == sparse_cost
        results[q] = {
            "maximum_units": units,
            "cost": str(cost),
            "sparse_cost": str(sparse_cost),
        }
    return results


def bernoulli_certificates():
    for b in range(2, 10):
        p = F(1, b)
        one_center = sum(
            p ** pop(s) * (1 - p) ** (b - pop(s)) for s in range(1 << b) if s == 1
        )
        assert one_center == p * (1 - p) ** (b - 1)
    return list(range(2, 10))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--output", type=Path, help="also write the summary to this JSON file"
    )
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with assertions enabled (omit -O and -OO)")
    component_atoms, coefficients = verify_component_law()
    result = {
        "component_atoms": component_atoms,
        "component_polynomial_coefficients": coefficients,
        "packets": verify_small_packets(),
        "large_packet": verify_large_packet(),
        "maximal_hosts": maximal_hosts(),
        "crowns": crown_certificates(),
        "projective_planes": plane_certificates(),
        "hall_colorings": hall_examples(),
        "packet_list_coloring": packet_lists(),
        "bernoulli_degrees": bernoulli_certificates(),
    }
    summary = json.dumps(result, sort_keys=True, indent=2) + "\n"
    if args.output:
        args.output.write_text(summary, encoding="utf-8")
    print(summary, end="")


if __name__ == "__main__":
    main()
