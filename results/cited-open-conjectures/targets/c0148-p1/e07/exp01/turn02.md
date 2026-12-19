```python
from pathlib import Path
import sys
work = next(Path(".").glob("wilson_pieri_*/pieri_w.py")).parent.resolve()
sys.path.insert(0,str(work))
from pieri_w import *

extra = r'''
from fractions import Fraction
from math import lcm, prod

class CertifiedEngine(Engine):
    def __init__(self,N):
        super().__init__(N)
        # Alternant extraction uses <= n! monomial coefficients, each
        # bounded by 2^n n! in (2.5): label the n positions and their signs.
        bound=(2**N)*factorial(N)**2
        self.w=8*((bound.bit_length()+2+7)//8)
        self.B=1<<self.w

@cache
def chi(p,rho):
    if not rho:
        return int(not p)
    r=rho[0]
    beta=tuple(x+len(p)-1-i for i,x in enumerate(p))
    ans=0
    for b in beta:
        y=b-r
        if y<0 or y in beta:
            continue
        v=sorted((set(beta)-{b})|{y},reverse=True)
        nu=tuple(x for i,z in enumerate(v) if (x:=z+i+1-len(v)))
        ans+=(-1)**sum(y<z<b for z in beta)*chi(nu,rho[1:])
    return ans

def gram_check(E,n,order,q=2,t=3):
    ps=parts(n)[::-1]
    W=[]
    chars=[[chi(lam,rho) for rho in ps] for lam in ps]
    for rho in ps:
        z=prod(k**m*factorial(m) for k,m in Counter(rho).items())
        W.append(Fraction(prod(1-q**r for r in rho),z*prod(1-t**r for r in rho)))
    den=lcm(*(x.denominator for x in W))
    W=[int(x*den) for x in W]
    checks=0
    for mu in order:
        row=[]
        for lam in ps:
            terms=E.unpack(mu,E.J[mu].get(lam,0))
            row.append(sum(v*q**a*t**b for a,b,v in terms))
            if lam>mu:
                assert not row[-1],(mu,lam)
        i=ps.index(mu)
        assert row[i]==prod(1-q**a*t**(l+1) for _,_,a,l in cells(mu))
        vec=[w*sum(row[j]*chars[j][k] for j in range(i+1)) for k,w in enumerate(W)]
        for j in range(i):
            assert sum(x*y for x,y in zip(vec,chars[j]))==0,(mu,ps[j])
        checks+=len(ps)
    return checks
'''
(work/"extra_w.py").write_text("from pieri_w import *\n"+extra)
from extra_w import *
start=monotonic()
E=CertifiedEngine(15)
checks=0
for n in range(1,16):
    order=E.level(n)
    if n<=10:
        checks+=gram_check(E,n,order)
    if n>=12:
        print(n,scan(E,n,order),"elapsed",round(monotonic()-start,1),flush=True)
    for mu in order:
        if len(mu)==3:
            del E.J[mu]
print("Exact Schur coordinates independently determined by (2.1) at q=2,t=3:",checks)
```
