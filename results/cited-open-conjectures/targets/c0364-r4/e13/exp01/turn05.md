```python
from itertools import combinations, combinations_with_replacement, permutations, product, accumulate
from functools import lru_cache, reduce
from collections import Counter
from fractions import Fraction
from math import gcd, lcm
import numpy as np
import sympy as sp
from scipy.optimize import linprog

orders=sorted(set(permutations((1,1,3,3))))
P=[tuple(accumulate(o))[:-1] for o in orders]
rev=[orders.index(o[::-1]) for o in orders]
types=[s for s in combinations_with_replacement(range(6),3) if s<=tuple(sorted(rev[i] for i in s))]
first={
"000":"113122122","001":"123123321","002":"133133333","003":"124124321",
"004":"123123321","005":"113113321","011":"133223223","012":"123232232",
"013":"123212212","014":"113121212","015":"123212321","022":"113132132",
"023":"122222112","024":"123232123","033":"113211211","034":"123122322",
"111":"133333333","112":"121121131","113":"121121111","114":"212222222",
"122":"212232232","123":"222242212","133":"212212212"}
def part(I):return tuple(i-j for j,i in reversed(list(enumerate(I))))
def reflect(I):return tuple(7-i for i in reversed(I))
def transpose_index(I):return reflect(tuple(i for i in range(8) if i not in I))

# An independent Horn list: use Jacobi--Trudi and the horizontal Pieri
# rule, then transpose Grassmannian diagrams to obtain ranks 5,6,7.
@lru_cache(None)
def chains(a,h,c):
    if not h:return int(a==c)
    if len(h)==1:return int(sum(c)-sum(a)==h[0] and all(x<=y for x,y in zip(a,c)) and all(x>=y for x,y in zip(a,c[1:])))
    upper=(c[0],)+tuple(min(x,y) for x,y in zip(a,c[1:]))
    return sum(chains(t,h[1:],c) for t in product(*(range(x,y+1) for x,y in zip(a,upper))) if sum(t)-sum(a)==h[0])
def pieri_lr(a,b,c):
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)):return 0
    m=sum(x>0 for x in b); ans=0
    for p in permutations(range(m)):
        h=[b[i]-i+p[i] for i in range(m)]
        if any(z<0 for z in h):continue
        odd=sum(x>y for x,y in combinations(p,2))%2
        ans+=(-1 if odd else 1)*chains(a,tuple(sorted((z for z in h if z),reverse=True)),c)
    return ans
horn=[]
for r in range(1,5):
    for I,J,L in combinations_with_replacement(combinations(range(8),r),3):
        if pieri_lr(part(I),part(J),part(reflect(L)))==1:
            for h in sorted(set(permutations((I,J,L)))):
                horn.append(h)
                if r<4:horn.append(tuple(transpose_index(t) for t in h))
print("Pieri Horn rows by rank",sorted(Counter(len(i) for i,j,l in horn).items()),flush=True)
sizes=np.array([len(i) for i,j,l in horn])[:,None]
blocks={}
for k,p in enumerate(P):
    v={i:tuple(sum(x<y for x in i) for y in p) for i,_,_ in horn}
    for a in range(3):blocks[k,a]=np.array([v[h[a]] for h in horn],dtype=np.int64)
def horn_matrix(s):
    return 8*np.hstack([blocks[k,a] for a,k in enumerate(s)])-sizes*np.concatenate([P[k] for k in s])

def boundary(s,x):
    a,b,h=(tuple(sum(d for d,p in zip(x[3*i:3*i+3],P[k]) if j<p) for j in range(8)) for i,k in enumerate(s))
    tr=sum(a)+sum(b)+sum(h)
    assert tr%8==0
    return a,b,tuple(tr//8-z for z in h[::-1])

sites=[(i,j) for i in range(8) for j in range(i+1)]
def tableaux(a,b,c):
    cells=[(i,j) for i in range(8) for j in range(c[i]-1,a[i]-1,-1)]
    idx={v:i for i,v in enumerate(cells)}
    edges=[(i,idx.get((i-1,j),-1),idx.get((i,j+1),-1)) for i,j in cells]
    word=[0]*len(cells); used=[0]*8; out=[]
    def visit(k):
        if k==len(word):
            assert tuple(used)==b
            cnt=Counter((i,v) for (i,_),v in zip(cells,word))
            out.append(tuple(cnt[t] for t in sites))
            return
        i,u,r=edges[k]
        for v in range(word[u]+1 if u>=0 else 0,(word[r] if r>=0 else i)+1):
            if used[v]>=b[v] or (v and used[v]>=used[v-1]):continue
            word[k]=v; used[v]+=1; visit(k+1); used[v]-=1
    visit(0)
    return np.array(out,dtype=np.int64)

# The real row-letter polytope is affinely isomorphic to the hive.
E=np.array([[int(i==k) for i,j in sites] for k in range(8)]+
           [[int(j==k) for i,j in sites] for k in range(8)])
K=sp.Matrix.hstack(*sp.Matrix(E).nullspace())
assert all(z.q==1 for z in K)
K=np.array(K.tolist(),dtype=np.int64)
assert K.shape==(36,21) and not (E@K).any()
G=np.array(np.eye(36,dtype=np.int64).tolist()+
    [[int(i==r-1 and v<j)-int(i==r and v<=j) for i,v in sites] for r in range(1,8) for j in range(8)]+
    [[int(i<r and v==j-1)-int(i<=r and v==j) for i,v in sites] for r in range(8) for j in range(1,8)],dtype=np.int64)
def integral_multiple(x):
    v=[Fraction(float(z)).limit_denominator(10**5) for z in x]
    d=lcm(*(q.denominator for q in v))
    return np.array([int(q*d) for q in v],dtype=object)
def dimension(a,b,c,T):
    rhs=np.array([*np.subtract(c,a),*b])
    assert np.all(T@E.T==rhs)
    g=np.array([0]*36+[a[r-1]-a[r] for r in range(1,8) for j in range(8)]+[0]*56)
    slack=T@G.T+g
    assert slack.min()>=0
    # At the average tableau only the following inequalities are tight.
    B=(G@K)[(slack==0).all(axis=0)]
    m=len(B)
    f=linprog([0]*21+[-1]*m,A_ub=np.hstack((-B,np.eye(m))),b_ub=np.zeros(m),
              bounds=[(None,None)]*21+[(0,1)]*m,method="highs")
    assert f.success
    v=B@integral_multiple(f.x[:21])
    assert min(v)>=0
    # A small step in this exact direction releases each positive row.
    # Prove every remaining tight row forced via a positive dependence.
    D=B[np.array(v==0,dtype=bool)]
    if len(D):
        f=linprog(np.ones(len(D)),A_eq=D.T,b_eq=np.zeros(21),bounds=(1,None),method="highs")
        assert f.success
        w=integral_multiple(f.x)
        assert min(w)>0 and not (w@D).any()
    return 21-sp.Matrix(D.tolist()).rank()
def rowstrings(t):
    return "/".join("".join(str(j+1)*int(v) for (r,j),v in zip(sites,t) if r==i) or "-" for i in range(8))

for s in types:
    tag="".join(map(str,s)); H=horn_matrix(s)
    if tag not in first:
        den=np.gcd.reduce(abs(H),axis=1)
        assert den.min()>0
        A=H//den[:,None]; ix={tuple(row):i for i,row in enumerate(A)}
        pair=next(((i,ix[tuple(-v)]) for i,v in enumerate(A) if tuple(-v) in ix),None)
        print(tag,"opposite Horn pair (zero-based subsets)",None if pair is None else tuple(horn[i] for i in pair),flush=True)
        continue
    x=tuple(map(int,first[tag])); a,b,c=boundary(s,x)
    slack=H@x
    if slack.min()<=0:
        print(tag,"DISCREPANCY: claimed strict seed",x,"minimum numerator",slack.min(),"Horn",horn[int(np.argmin(slack))],flush=True)
        continue
    assert not (slack%8).any()
    T=tableaux(a,b,c)
    print(tag,"minimum proper Horn slack",min(slack)//8,"exact tableaux",len(T),
          "base affine rank",sp.Matrix((T[1:]-T[0]).tolist()).rank(),
          "certified real hive dimension",dimension(a,b,c,T),flush=True)
    if tag=="000":print("000 base tableaux, rows left to right:",[rowstrings(t) for t in T],flush=True)
```
