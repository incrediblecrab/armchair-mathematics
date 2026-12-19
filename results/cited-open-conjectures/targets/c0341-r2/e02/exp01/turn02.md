```python
import sys, time
sys.path.insert(0, "/tmp/subdivision_lp_v6brmbc1")
from subproj import core_cached, test_pattern

for name in ("prism", "W5"):
    n, E, cycles, orbits = core_cached(name)
    total = [0]*4
    bad = []
    with_lp = 0
    start = time.monotonic()
    for p in orbits:
        stats, flagged = test_pattern(name, p)
        total = [a+b for a,b in zip(total, stats)]
        with_lp += bool(stats[3])
        bad.extend(flagged)
    assert total[1] == total[2] + total[3]
    print(name, "parity patterns", sum(orbits.values()), "orbits", len(orbits),
          "orbits needing LP", with_lp,
          "[recession,finite,symmetric shortcut,explicit LP]", total,
          "flagged", len(bad), "examples (p,L,K,z)", bad[:10],
          "seconds", round(time.monotonic()-start, 2), flush=True)
```

