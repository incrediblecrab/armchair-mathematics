```python
from pathlib import Path
work = Path("/tmp/three_row_rank_dj5ggdtq")
exec(compile((work/"search.py").read_text(),"search.py","exec"))
scan(3,shapes(3))

from math import prod
for u in range(8,12):
    ls=[lam for lam in shapes(4) if lam[0]==u]
    dims=[prod(l[i]-l[j]+j-i for i,j in combinations(range(4),2))//12
          for lam in ls for l in [lam+(0,)]]
    print("m=4 width",u,"shapes",len(ls),"tableaux before residue filter",sum(dims),
          "largest shape dimension",max(dims),flush=True)
```
