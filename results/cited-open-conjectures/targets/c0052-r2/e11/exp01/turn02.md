```python
from pathlib import Path
work = Path("/tmp/schett6_u2v85swy")
engine = r'''
from core import *
import pickle, time, sys
from pathlib import Path
from collections import Counter
home=Path(__file__).parent
import core

buildop=core.op
@cache
def diskop(s,m,r,tail=False):
    f=home/f"op_{s}_{m}_{r}_{int(tail)}.pkl"
    if f.exists():
        with f.open("rb") as h: return pickle.load(h)
    z=buildop(s,m,r,tail)
    buildop.cache_clear()
    with f.open("wb") as h: pickle.dump(z,h,protocol=5)
    return z
core.op=diskop

def signs(Z,x):
    p,q=x.numerator,x.denominator
    return Z[:,0]*q**3-Z[:,1]*(p*q*q)+Z[:,2]*(p*p*q)-Z[:,3]*p**3

def fast(Z,s):
    # Constraint generation: each failed rational witness supplies a new
    # cubic. Only discard a branch after exact isolation on the active set.
    a,b=(Fr(1,16),Fr(1)) if s==0 else (Fr(1,10),Fr(4,3))
    active=set()
    while True:
        bad1=np.flatnonzero(signs(Z,a)>0)
        bad2=np.flatnonzero(signs(Z,b)<0)
        if not (len(bad1) or len(bad2)): return ("yes",str(a),str(b))
        old=len(active)
        for bad in (bad1,bad2):
            for i in list(bad[:2])+list(bad[-2:]):
                line=tuple(map(int,Z[i]))
                div=gcd(*line)
                active.add(tuple(v//div for v in line))
        assert old<len(active)
        ans=separate(active)
        if ans[0]!="yes": return ans
        a,b=Fr(ans[1]),Fr(ans[2])

def disc(g):
    A,B,C,E=g
    return C*C*B*B-4*E*B**3-4*C**3*A-27*E*E*A*A+18*A*B*C*E

def check_actual(parts,row):
    g=tuple(map(int,row))
    assert min(g)>=0 and sum(g)>0
    if g[-1]:
        if disc(g)<0:
            t=sp.Symbol("t")
            P=sp.Poly(sum(c*t**j*(1+t)**(6-2*j) for j,c in enumerate(g)),t)
            Q=P.sqf_part()
            raise ValueError(("counterexample",parts,sum(parts)//2-6,g,P.as_expr(),
                              Q.degree(),Q.count_roots(-sp.oo,sp.oo)))
    else:
        assert g[1]**2>=4*g[0]*g[2]

def initial(s):
    return dict(front=[((),term(s))],idx=0,nxt=[],depth=0,
                closed=Counter(),empty=[],tails=[],examples={},record=[])

def run(s,maxdepth,seconds):
    path=home/f"state_{s}.pkl"
    if path.exists():
        with path.open("rb") as f: st=pickle.load(f)
    else: st=initial(s)
    begin=time.monotonic()
    R=12+s
    while st["front"] and st["depth"]<maxdepth and time.monotonic()-begin<seconds:
        suffix,W=st["front"][st["idx"]]
        m=sum(suffix)
        for r in range(1,R+2):
            tail=r>=R
            Z=pull(s,m,r,W,tail)
            result=fast(Z,s)
            parts=(r,)+suffix
            if result[0]=="yes":
                key=tuple(result[1:3])
                st["closed"][key]+=1
                st["examples"].setdefault(key,(parts,tail))
                continue
            if tail:
                st["tails"].append((parts,result))
                continue
            n=len(layout(s,canon(s,m+r)))
            if len(Z)>n:
                check_actual(parts,Z[n])
                st["empty"].append((parts,tuple(Z[n])))
            st["nxt"].append((parts,Z[:n].copy()))
        st["idx"]+=1
        if st["idx"]==len(st["front"]):
            st["depth"]+=1
            st["record"].append((st["depth"],len(st["nxt"]),sum(st["closed"].values()),
                                 len(st["empty"]),len(st["tails"])))
            print("parity, (depth,open,cumulative closed,empty checks,unclosed tails)",
                  s,st["record"][-1],flush=True)
            st["front"],st["nxt"],st["idx"]=st["nxt"],[],0
    with path.open("wb") as f: pickle.dump(st,f,protocol=5)
    print("checkpoint",s,st["depth"],st["idx"],"/",len(st["front"]),
          "open children",len(st["nxt"]),"witness pairs",len(st["closed"]),
          "tail issues",st["tails"][:2],"elapsed",round(time.monotonic()-begin,1),flush=True)
'''
(work/"engine.py").write_text(engine)
import sys
sys.path.insert(0,str(work))
import engine as en
for s in (0,1):
    en.run(s,5,125)
```
