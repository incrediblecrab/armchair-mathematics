```python
from pathlib import Path
from fractions import Fraction

module = Path("/tmp/dual_chow_cographic_33sqsrtv/experiment.py")
src = module.read_text()
src = src.replace("    stats = []", """    stats = []
    worst = None
    below_four = 0
    degree_drops = 0""")
src = src.replace("            d,neg = sturm(g)", """            degree_drops += int(g[-1] == 0)
            misses_sufficient_bound = False
            for j in range(1,len(g)-1):
                num,den = g[j]**2,g[j-1]*g[j+1]
                if not den:
                    continue
                misses_sufficient_bound |= num <= 4*den
                if worst is None or num*worst[1] < worst[0]*den:
                    worst = num,den,r,j
            below_four += misses_sufficient_bound
            d,neg = sturm(g)""")
src = src.replace("    return True", """    a,b,r,j = worst
    print("summary",n,"labeled",sum(v[1] for v in stats),
          "rank_gamma_pairs",sum(v[2] for v in stats),
          "gamma_degree_drops",degree_drops,"not_strict_Kurtz",below_four,
          "min_adjacent_ratio",str(Fraction(a,b)),"at_rank_index",(r,j),flush=True)
    return True""")
exec(compile(src, str(module), "exec"))
for n in (2, 3, 4):
    if not solve(n):
        break
```
