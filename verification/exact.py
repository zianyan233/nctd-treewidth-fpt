from itertools import combinations, product

if not __debug__:
    raise SystemExit("Exact verification requires ordinary Python, not python -O.")


def power(S):
    S = tuple(sorted(S))
    return (frozenset(K) for n in range(len(S) + 1) for K in combinations(S, n))


def is_non_clashing(P, T):
    return all((T[c] | T[d]) & (P[c] ^ P[d]) for c, d in combinations(P, 2))


def exact_exists(P, examples, k, positive):
    rows = tuple(P)
    options = [[W for W in power(P[c] if positive else examples) if len(W) <= k]
               for c in rows]
    return any(is_non_clashing(P, dict(zip(rows, W))) for W in product(*options))


def verify_crown():
    # The additional example 99 makes F a nontrivial compression of P(u).
    for m in range(1, 9):
        F = frozenset(range(m))
        P = {"u": F | {99},
             **{f"w{i}": (F - {i}) | {99} for i in F}}
        choices = list(P)

        def same_profile(J):
            return all(not (J <= P[d]) or P["u"] <= P[d] for d in choices)

        assert same_profile(F)
        assert all(not same_profile(F - {i}) for i in F)
        witness = {i: next(d for d in choices
                           if F - {i} <= P[d] and not P["u"] <= P[d]) for i in F}
        assert len(set(witness.values())) == m
        edges = {(witness[i], j) for i in F for j in F if j in P[witness[i]]}
        assert len(edges) == m * (m - 1)
        assert all(sum(c == w for c, _ in edges) == m - 1 for w in witness.values())
        assert all(sum(j == i for _, j in edges) == m - 1 for i in F)


def verify_swap():
    # Three bags form a path: the middle bag separates u from both x and y.
    # v is in the separator; x,y share its concept trace. Only (u,v)
    # depends on the negative occurrence. Verify graph decomposition first.
    P = {"u": frozenset({"p", "s"}), "v": frozenset({"p", "x", "y"})}
    A = {"u": frozenset({"p"}), "v": frozenset({"p"})}
    bags = [
        {("C", "u"), ("X", "p"), ("X", "s")},
        {("C", "v"), ("X", "p")},
        {("C", "v"), ("X", "x"), ("X", "y")},
    ]
    assert all(any({("C", c), ("X", x)} <= b for b in bags)
               for c, P_c in P.items() for x in P_c)
    for vertex in set.union(*bags):
        support = [i for i, b in enumerate(bags) if vertex in b]
        assert support == list(range(min(support), max(support) + 1))
    assert all((x in P[c]) == (y in P[c])
               for tag, c in bags[1] if tag == "C" for x, y in [("x", "y")])
    for new_already_chosen in [False, True]:
        B = {"u": frozenset({"x", "y"} if new_already_chosen else {"x"}),
             "v": frozenset()}
        original = {c: A[c] | B[c] for c in P}
        assert is_non_clashing(P, original)
        changed = dict(B)
        changed["u"] = (B["u"] - {"x"}) | {"y"}
        assert all(not (changed[c] & P[c]) for c in P)
        assert all(len(changed[c]) <= len(B[c]) for c in P)
        assert sum(map(len, changed.values())) == 1
        assert is_non_clashing(P, {c: A[c] | changed[c] for c in P})
    # With the relevant rival's incidence broken, replacement fails.
    broken = dict(P, v=frozenset({"p", "x"}))
    assert not is_non_clashing(broken, {"u": frozenset({"p", "y"}),
                                       "v": frozenset({"p"})})


def verify_both_variants():
    X = frozenset(range(4))
    P = {i: frozenset({(i - 1) % 4, i, (i + 1) % 4}) for i in X}
    assert is_non_clashing(P, {i: frozenset({(i + 2) % 4}) for i in X})
    assert not exact_exists(P, X, 0, positive=False)
    assert not exact_exists(P, X, 0, positive=True)
    assert exact_exists(P, X, 1, positive=False)
    assert not exact_exists(P, X, 1, positive=True)
    assert exact_exists(P, X, 2, positive=True)


if __name__ == "__main__":
    verify_crown()
    verify_swap()
    verify_both_variants()
    print("PASS: eight crown sizes; replacement/new-already-selected/negative control;"
          " C4 exact mixed/positive optima 1/2")
