```python
import os, tempfile, time
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="bipyramid-", dir=".")).resolve()
source = r'''
import itertools, math, time
from collections import Counter
from fractions import Fraction
import numpy as np

E = [(i,(i+1)%5) for i in range(5)] + [(i,a) for a in (5,6) for i in range(5)]
ei = {tuple(sorted(e)):i for i,e in enumerate(E)}
ALL = (1<<15)-1
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

def edge(u,v):
    return ei[tuple(sorted((u,v)))]

def cycle_masks():
    out=set()
    for h in range(3,8):
        for vs in itertools.combinations(range(7),h):
            for tail in itertools.permutations(vs[1:]):
                if tail[0]>tail[-1]: continue
                p=(vs[0],)+tail
                edges=[tuple(sorted((p[i-1],p[i]))) for i in range(h)]
                if all(e in ei for e in edges):
                    out.add(sum(1<<ei[e] for e in edges))
    return sorted(out,key=lambda c:(c.bit_count(),c))
C=cycle_masks()

def representatives():
    perms=[]
    for a,d,s in itertools.product(range(5),(1,-1),(0,1)):
        f=[(a+d*i)%5 for i in range(5)]+[5+s,6-s]
        perms.append([edge(f[u],f[v]) for u,v in E])
    seen=set()
    reps=[]
    for o in range(ALL,-1,-1):
        if o in seen: continue
        orb={sum(1<<p[i] for i in bits(o)) for p in perms}
        seen.update(orb)
        reps.append((o,len(orb)))
    assert len(seen)==32768
    return reps
REPS=representatives()

class Color2:
    def __init__(self,petersen):
        if petersen:
            vals=[j for j in range(32) if j.bit_count()==2]
            # Apex 5 has palette 3. Representatives at intersection sizes 2,1,0.
            a,b=3,[3,5,12]
        else:
            vals=list(range(5))
            a,b=0,[0,1,2]
        n=len(vals)**5
        R=np.indices((len(vals),)*5,dtype=np.int16).reshape(5,-1)
        V=np.empty((7,3*n),dtype=np.int16)
        V[:5]=np.tile(np.array(vals,dtype=np.int16)[R],3)
        V[5]=a
        V[6]=np.repeat(b,n)
        self.full=(1<<(3*n))-1
        self.T={}
        pop=np.array([i.bit_count() for i in range(32)])
        for l in (1,2,3):
            tab=[]
            for u,v in E:
                if petersen:
                    D=pop[V[u]^V[v]]
                    ok=(5-D if l%2 else D)<=l
                else:
                    diff=(V[u]-V[v])%5
                    ok=np.isin(diff,[z%5 for z in range(-l,l+1,2)])
                tab.append(int.from_bytes(np.packbits(ok,bitorder="little").tobytes(),"little"))
            for j in range(3):
                t=[self.full]
                for i in range(5):
                    t.extend([x&tab[5*j+i] for x in t])
                self.T[l,j]=t

    def accepts(self,o,p,r):
        z=self.full
        for l,m in ((1,o&~p),(2,ALL&~(o|p)),(3,o&p&~r)):
            for j in range(3):
                v=m&31
                if v:
                    z &= self.T[l,j][v]
                    if not z: return False
                m >>= 5
        return True

def lp2(o,p,r):
    from scipy.optimize import linprog
    L=[(1 if (o>>i)&1 else 2)+2*((p>>i)&1)+2*((r>>i)&1) for i in range(15)]
    m=np.arange(128,dtype=int)
    V=np.array([(m>>v)&1 for v in range(7)])
    A=np.vstack([np.ones(128,dtype=int),V])
    B=np.array([1-(V[u]^V[v]) if l%2 else V[u]^V[v] for (u,v),l in zip(E,L)])
    rhs=np.array([5]+[2]*7)
    sol=linprog(np.zeros(128),A_ub=B,b_ub=L,A_eq=A,b_eq=rhs,method="highs-ds")
    if not sol.success: return None
    x=[Fraction(float(z)).limit_denominator(100000) for z in sol.x]
    den=math.lcm(*(z.denominator for z in x))
    X=np.array([int(z*den) for z in x],dtype=object)
    if min(X)<0 or not np.all(A@X==rhs*den) or not np.all(B@X<=np.array(L)*den):
        raise ArithmeticError(("uncertified LP solution",L))
    return den

def search2(o,small,big,stats,examples):
    short=[(c,2*c.bit_count()-(o&c).bit_count()) for c in C if (o&c).bit_count()%2]
    tri=[c for c,g in short if g==3]
    five=[c for c,g in short if g==5]
    seen=set()
    stack=[(0,0)]
    while stack:
        p,r=stack.pop()
        key=p|(r<<15)
        if key in seen: continue
        seen.add(key)
        stats["states"]+=1
        bad=next((c for c in tri if not c&p),0)
        if not bad:
            if small.accepts(o,p,r):
                stats["C5"]+=1
                continue
            if big.accepts(o,p,r):
                stats["Petersen"]+=1
                examples.setdefault("needs_Petersen_test",(o,p,r))
                continue
            bad=next((c for c in tri if not c&r and (c&p).bit_count()<2),0)
            if not bad: bad=next((c for c in five if not c&p),0)
            if not bad:
                d=lp2(o,p,r)
                if d is None:
                    return (o,p,r)
                stats["fractional_only"]+=1
                stats["max_den"]=max(stats["max_den"],d)
                examples.setdefault("fractional_only",(o,p,r,d))
                continue
        stats["branch"]+=1
        for i in bits(bad):
            b=1<<i
            if not p&b: stack.append((p|b,r))
            elif o&b and not r&b: stack.append((p,r|b))
            else: raise AssertionError("short odd cycle through capped edge")
    return None

def run2(start=0,seconds=210):
    small,big=Color2(False),Color2(True)
    stats=Counter()
    examples={}
    t=time.monotonic()
    covered=0
    for j in range(start,len(REPS)):
        o,size=REPS[j]
        candidate=search2(o,small,big,stats,examples)
        if candidate is not None:
            O,P,R=candidate
            L=[(1 if O>>i&1 else 2)+2*(P>>i&1)+2*(R>>i&1) for i in range(15)]
            print("LP obstruction: needs exact expanded-graph dual",L)
            return
        covered+=size
        if time.monotonic()-t>=seconds: break
    print("orbit interval [start,end), labeled parities covered:",start,j+1,covered,
          "of",len(REPS),"orbits; counts:",dict(stats),"examples:",examples,
          "seconds:",round(time.monotonic()-t,2),flush=True)
'''
path = work/"bip.py"
with path.open("x") as f:
    f.write(source)
print("Reusable module:",path,flush=True)
exec(compile(source,str(path),"exec"))
print("Core cycles by edge count:",dict(Counter(c.bit_count() for c in C)),flush=True)
run2()
```
