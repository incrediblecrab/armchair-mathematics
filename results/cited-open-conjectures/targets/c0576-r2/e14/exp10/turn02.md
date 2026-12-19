```python
from itertools import combinations, combinations_with_replacement
from collections import Counter

# Enumerate effective multiplicity multisets before assigning the 15 labelled edges.
# With just X, minimal volume is 6(h^2-sum v_i^2)-2 per optional double.
# With K too and no common K,X plane, the correction is
# -4-3h + sum_{optional doubles on m_K}(3*c_i+4), at most 8
# by sum_{m_K} c_i <= h. A common plane needs height >=3 but meets T in <=1.
def c2(x): return x*(x-1)//2
shapes={}
for h in range(3,9):
    rows=[]
    def rec(prefix,cap,sq,score):
        if score>c2(h-1):
            rows.append((prefix,sq,score))
        if len(prefix)==15: return
        for j in range(1,cap+1):
            if sq+j*j>h*h+1: break
            rec(prefix+(j,),j,sq+j*j,score+c2(j))
    rec((),h,0,0)
    shapes[h]=rows
    print("h",h,"shapes",len(rows),"by largest",sorted(Counter(v[0] for v,_,_ in rows).items()),
          "by number >=2",sorted(Counter(sum(x>=2 for x in v) for v,_,_ in rows).items()))
    print("cores (omit ones)",sorted(set(tuple(x for x in v if x>=2) for v,_,_ in rows)))
```
