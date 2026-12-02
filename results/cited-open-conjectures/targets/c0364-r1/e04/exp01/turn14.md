```python
from itertools import product, combinations
from collections import Counter
import sympy as sp

# Extract a small, directly checkable seed certificate on a completed
# rank-seven face. Check membership in the dominance order by exhibiting
# a tableau of the difference, independently of all Horn/SAT code.
b = ((3,2,2,2,1,1,0), (6,5,4,3,2,1,0), (7,6,5,5,4,3,2))
n = 7

def gaps(p):
    return tuple(x-y for x,y in zip(p,p[1:]))

def part(g,z=0):
    return tuple(z+sum(g[j:]) for j in range(len(g)+1))

def diff(b,a):
    return tuple(tuple(i-j for i,j in zip(x,y)) for x,y in zip(b,a))

def tableaux(tr,cap=None):
    a,m,v=tr
    if (sum(a)+sum(m)!=sum(v) or any(x>y for x,y in zip(a,v))
        or any(min(p)<0 or min(gaps(p))<0 for p in tr)):
        return []
    cells=[(i,j) for i in range(n) for j in range(v[i]-1,a[i]-1,-1)]
    idx={c:k for k,c in enumerate(cells)}
    nb=[(idx.get((i-1,j),-1),idx.get((i,j+1),-1),i) for i,j in cells]
    u,w,out=[0]*n,[0]*len(cells),[]
    def visit(k):
        if k==len(w):
            out.append(tuple(x+1 for x in w))
            return
        t,r,i=nb[k]
        for x in range(w[t]+1 if t>=0 else 0,1+min(i,w[r] if r>=0 else n-1)):
            if u[x]==m[x] or (x and u[x]==u[x-1]): continue
            u[x]+=1
            w[k]=x
            visit(k+1)
            u[x]-=1
            if cap is not None and len(out)>=cap: return
    visit(0)
    return out

def params(tr,word):
    a,m,v=tr
    rows=[Counter() for _ in range(n)]
    k=0
    for i in range(n):
        for j in range(v[i]-a[i]):
            rows[i][word[k]]+=1
            k+=1
    assert k==len(word)
    return tuple(sum(a[:x+y])+sum(r[t] for r in rows[:x+y] for t in range(1,y+1))
                 for x in range(1,n) for y in range(1,n-x))

words=tableaux(b)
h=[params(b,w) for w in words]
D=sp.Matrix([[a-c for a,c in zip(p,h[0])] for p in h[1:]])
piv=D.rref()[1]
print("target:",b,"exact LR count",len(words),"affine rank of integer hives",len(piv))
if D.rows==len(piv):
    print("nonzero integer minor:",piv,D[:,list(piv)].det())

# Because b_lambda and b_mu end in zero, any dominated partition
# boundary must also have those zeros. The three gap bounds and the
# trace then exhaust every possible seed, not just binary guesses.
G=[list(product(*(range(t+1) for t in gaps(p)))) for p in b]
candidates=[]
for ga,gm,gv in product(*G):
    a,m,v0=part(ga),part(gm),part(gv)
    z,r=divmod(sum(a)+sum(m)-sum(v0),7)
    if r or not 0<=z<=b[2][-1]: continue
    s=(a,m,part(gv,z))
    candidates.append((sum(s[2]),s))
candidates.sort()
best=None
rejected=Counter()
for size,s in candidates:
    ws=tableaux(s,4)
    if len(ws)<4:
        rejected["fewer than four at seed"]+=1
        continue
    d=diff(b,s)
    wd=tableaux(d,1)
    if not wd:
        rejected["difference infeasible"]+=1
        continue
    best=(size,s,d,tableaux(s),wd[0])
    break
assert best is not None
size,s,d,ws,wd=best
print("minimum dominated four-hive seed by outer size:",size,
      "seed",s,"exact coefficient",len(ws))
print("four LR reverse-row words (skew nu/lambda):",ws[:4])
print("difference:",d,"one LR reverse-row word:",wd)
target=set(h)
shift=params(d,wd)
translated=[tuple(i+j for i,j in zip(params(s,w),shift)) for w in ws[:4]]
assert len(set(translated))==4 and set(translated)<=target
print("four translated hives verified among the target hives;",
      "all gap/trace candidates",len(candidates),"earlier rejections",dict(rejected))
```
