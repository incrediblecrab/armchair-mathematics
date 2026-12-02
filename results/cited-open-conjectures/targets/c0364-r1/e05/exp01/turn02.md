```python
from pathlib import Path
import sys, time
work = Path("/home/runner/work/_temp/w/hive8-auc7h1ae")
sys.path.insert(0,str(work))
from engine import *
from fractions import Fraction as Q

def tight_lower(S):
    ids=[i for i in range(84) if S>>i&1]
    M=B[:,ids]
    lo=np.zeros(84,dtype=np.int64)
    for j,i in enumerate(ids):
        c=np.zeros(len(ids),dtype=np.int64); c[j]=1
        r=linprog(c,A_eq=M,b_eq=np.zeros(42),bounds=(1,None),method="highs")
        assert r.success
        y=[Q(float(a)).limit_denominator(10000) for a in r.eqlin.marginals]
        q=math.lcm(*(v.denominator for v in y))
        y=np.array([int(a*q) for a in y],dtype=np.int64)
        red=q*c-M.T@y
        assert min(red)>=0
        lo[i]=(int(sum(red))+q-1)//q
        assert lo[i]>=1
    return lo

def plane_moves(S,lo,rad=6):
    K=kernel(A[lo==0])
    assert len(K)==2
    U=np.array(K).T
    # Parametrize by two *actual height coordinates*, so that nonsaturated
    # pairs of basis vectors do not miss the lattice between them.
    _,p,q=min((abs(int(U[p,0]*U[q,1]-U[p,1]*U[q,0])),p,q)
              for p,q in itertools.combinations(range(21),2)
              if U[p,0]*U[q,1]!=U[p,1]*U[q,0])
    a,b=U[p]; c,d=U[q]
    N=U@np.array([[d,-b],[-c,a]])
    det=a*d-b*c
    out=[]
    for x,y in itertools.product(range(-rad,rad+1),repeat=2):
        if (x,y)==(0,0): continue
        v=N[:,0]*x+N[:,1]*y
        if not (v%det).any() and np.min(lo+A@(v//det))>=0:
            out.append((x,y,tuple(map(int,v//det))))
    return (p,q),out

miss=[]; hist=Counter()
for ln in (work/"cost19.tsv").read_text().splitlines():
    a,b,c,s,d,m=ln.split()
    if int(d)>=2 and int(m)<3:
        t=tuple(map(int,(a,b,c))); S=int(s,16)
        lo=np.array([(S>>i)&1 for i in range(84)])
        piv,mv=plane_moves(S,lo)
        m1=len(mv)
        if m1<3: lo=tight_lower(S); piv,mv=plane_moves(S,lo)
        hist[m1,len(mv)]+=1
        if len(mv)<3: miss.append(t)
        print("wall",t,"free heights",[I[i] for i in piv],
              "reinforced minima",[(i,int(x)) for i,x in enumerate(lo) if x>1],
              "moves",[v[:2] for v in mv])
print("exception histogram before/after",sorted(hist.items()),"unresolved",miss,flush=True)

st=time.monotonic()
rows=[]
for idx,t in enumerate(cohort(18)):
    if time.monotonic()-st>170: break
    S=maxsupport(t); d,m=check(S)
    rows.append((*t,hex(S),d,m))
with (work/"cost18.tsv").open("w") as out:
    for row in rows: print(*row,sep="\t",file=out)
print("cost 18:",len(rows),"of",sum(1 for _ in cohort(18)),
      sorted(Counter(row[-2:] for row in rows).items()))
print("number of dihedral wall orbits by cost >=19",
      [(j,sum(1 for _ in cohort(j))) for j in range(19,85)
       if j in {x+y+z for x in set(cost) for y in set(cost) for z in set(cost)}])
```
