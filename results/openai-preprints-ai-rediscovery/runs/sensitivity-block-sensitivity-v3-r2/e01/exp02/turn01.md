```python
from itertools import combinations
from threading import Timer
from pysat.solvers import Glucose4

def search(k, m, seconds):
    n = k * m
    size = 1 << n
    endpoints = [((1 << k) - 1) << (k * r) for r in range(m)]
    triples = list(combinations(range(n), k + 1))
    with Glucose4(with_proof=True) as s:
        s.add_clause([-1])  # variable number = vertex mask + 1
        for e in endpoints:
            s.add_clause([e + 1])
        for x in range(size):
            for dirs in triples:
                ns = [(x ^ (1 << i)) + 1 for i in dirs]
                s.add_clause([-(x + 1), *ns])
                s.add_clause([x + 1, *(-v for v in ns)])
        timer = Timer(seconds, s.interrupt)
        timer.start()
        try:
            result = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print((k, m), {True: "SAT", False: "UNSAT", None: "timeout"}[result],
              "conflicts", s.accum_stats()["conflicts"], flush=True)
        if result is True:
            ones = {v - 1 for v in s.get_model() if v > 0}
            sensitivity = max(sum(((x in ones) != ((x ^ (1 << i)) in ones))
                                  for i in range(n)) for x in range(size))
            assert 0 not in ones and all(e in ones for e in endpoints)
            assert sensitivity <= k
            print("true vertex masks:", sorted(ones), "sensitivity:", sensitivity, flush=True)
        elif result is False:
            proof = s.get_proof()
            print("proof lines:", len(proof), "last line:", proof[-1:] if proof else [], flush=True)

search(2, 3, 10)
search(2, 5, 245)
```
