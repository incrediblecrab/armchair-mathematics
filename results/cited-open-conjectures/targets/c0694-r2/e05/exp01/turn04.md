```python
from pinorbits import Orbits
from collections import Counter
import numpy as np

def eliminate(rows, p, pins, bad):
    piv = {}
    for d, coeff, rhs in rows:
        a = {f:v%p for f,v in coeff.items() if f not in bad and f not in pins and v%p}
        b = (rhs-sum(coeff.get(f,0) for f in pins))%p
        while a:
            j = min(a)
            if j not in piv:
                inv = pow(a[j],-1,p)
                piv[j] = ({f:(v*inv)%p for f,v in a.items()}, b*inv%p)
                break
            u, h = piv[j]
            t = a[j]
            for f,v in u.items():
                w = (a.get(f,0)-t*v)%p
                if w:
                    a[f]=w
                else:
                    a.pop(f,None)
            b = (b-t*h)%p
        else:
            if b:
                return len(piv), (d,b)
    return len(piv), None

for lens in [(5,), (4,2)]:
    O = Orbits(lens)
    bad,pins = O.pins()
    for p in (2,3,5,7,11):
        unit = (O.size%p)!=0
        nr = np.count_nonzero(unit & (O.par==1))
        nc = np.count_nonzero(unit & (O.par==0))
        v = O.size.copy()
        val = np.zeros(len(v),np.int8)
        m = v%p==0
        while m.any():
            val[m]+=1
            v[m]//=p
            m = v%p==0
        print("branch",lens,"prime",p,"unit rows/cols",nr,nc,
              "odd valuation histogram",np.bincount(val[O.par==1]).tolist(),flush=True)
        if nr<=12000:
            def rows():
                for d in np.flatnonzero(unit & (O.par==1)):
                    a=O.rows(d)
                    assert all(unit[f] or w%p==0 for f,w in a.items())
                    yield int(d),a,int(O.size[d])
            rk,fail=eliminate(rows(),p,pins,bad)
            print("  exact modular rank; first inconsistent row/residue",rk,fail,flush=True)
```
