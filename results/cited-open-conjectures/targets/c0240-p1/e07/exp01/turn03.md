```python
from pathlib import Path
from collections import Counter
import pickle

# Execute the helper in the working directory, independently of sys.path.
# Reconstruct it below if this runner did not retain the preceding file.
helper = Path("nine_torus.py")
if not helper.is_file():
    helper.write_text(r'''
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from math import gcd
from collections import Counter

def parts(n,k,lo=1):
    if not k:
        if not n: yield ()
        return
    for i in range(lo,n//k+1):
        for p in parts(n-i,k-1,i): yield (i,)+p

def roots(edges):
    for cyc,o in [(0,1)]+[(c,o) for o in range(3,edges+1) for c in range(1,edges//o+1)]:
        for pp in parts(9-cyc*o,9-edges):
            lens=(o,)*cyc+pp
            d=len(lens)-1+int(not cyc)
            X=[]
            for j,L in enumerate(lens):
                for i in range(L):
                    v=[0]*d
                    if not cyc: v[0]=i
                    if j: v[j-1+int(not cyc)]=1
                    X.append(tuple(v)+(i%o,))
            yield (cyc,o,pp),(o,tuple(X))

def det(A):
    if not A: return 1
    if len(A)==1: return A[0][0]
    if len(A)==2: return A[0][0]*A[1][1]-A[0][1]*A[1][0]
    return sum((-1)**i*a*det([r[:i]+r[i+1:] for r in A[1:]])
               for i,a in enumerate(A[0]) if a)

@lru_cache(maxsize=16384)
def wedge(V):
    d=len(V[0])
    W={I:det([V[i] for i in I]) for I in combinations(range(len(V)),d)}
    g=gcd(*W.values())
    if next(a for a in W.values() if a)<0: g=-g
    W={I:a//g for I,a in W.items()}
    J=tuple(tuple((i,(-1)**k*W[T[:k]+T[k+1:]]) for k,i in enumerate(T)
                  if W[T[:k]+T[k+1:]]) for T in combinations(range(len(V)),d+1))
    return tuple(W.values()),J

def flatkey(m,X):
    W,J=wedge(tuple(v[:-1] for v in X))
    C=tuple(sum(a*X[i][-1] for i,a in row)%m for row in J)
    g=gcd(m,*C)
    return W,m//g,tuple(c//g for c in C)

def eg(a,b):
    if not b: return abs(a),1 if a>=0 else -1,0
    g,x,y=eg(b,a%b)
    return g,y,x-(a//b)*y

def cut(m,X,h):
    v=h[:-1]; d=len(v)
    cols=[tuple(int(i==j) for i in range(d)) for j in range(d)]
    a=v[0]
    if a<0: a=-a; cols[0]=tuple(-x for x in cols[0])
    for j in range(1,d):
        b=v[j]
        if not b: continue
        g,s,t=eg(a,b)
        u,w=cols[0],cols[j]
        cols[0]=tuple(s*x+t*y for x,y in zip(u,w))
        cols[j]=tuple((-b//g)*x+(a//g)*y for x,y in zip(u,w))
        a=g
    M=m*a
    rows=[tuple(sum(x*y for x,y in zip(col,r)) for col in cols) for r in X]
    for j in range(a):
        C=tuple((q[0]*(j*m-h[-1])+r[-1]*a)%M for q,r in zip(rows,X))
        den=gcd(M,*C)
        yield M//den,tuple(q[1:]+(c//den,) for q,c in zip(rows,C))

def walls(m,X,degree):
    sums=set()
    for I in combinations_with_replacement(range(len(X)),degree):
        r=tuple(map(sum,zip(*(X[i] for i in I))))
        sums.add(r[:-1]+(r[-1]%m,))
    out=set()
    for a,b in combinations(sorted(sums),2):
        v=tuple(y-x for x,y in zip(a,b))
        if any(v[:-1]): out.add(v[:-1]+(v[-1]%m,))
    return out

def arrange(root,degree,visit):
    seen=set()
    def walk(m,X):
        if len(set(X))<len(X): return
        d=len(X[0])-1
        key=flatkey(m,X) if d else (m,X)
        if key in seen: return
        seen.add(key)
        descend=visit(m,X,d)
        if d and descend is not False:
            for h in walls(m,X,degree):
                for M,Y in cut(m,X,h): walk(M,Y)
    walk(*root)

@lru_cache(maxsize=128)
def units(n): return [i for i in range(1,n) if gcd(i,n)==1]

def affine(n,D):
    return min(tuple(sorted(a*(x-t)%n for x in D)) for a in units(n) for t in D)
''')
exec(compile(helper.read_text(), str(helper), "exec"), globals())

extra = Path("nine_anchor3.py")
extra.write_text(r'''
from functools import lru_cache

def subbits(a):
    s=a; v=1
    while s:
        v |= 1<<s
        s=(s-1)&a
    return v

SB=tuple(map(subbits,range(512)))
SMALL=1+sum(1<<(1<<i) for i in range(9))
BIG=SB[511]^SMALL

def dif(m,a,b):
    if len(a)==1: return (a[-1]-b[-1])%m
    return tuple(x-y for x,y in zip(a[:-1],b[:-1]))+((a[-1]-b[-1])%m,)

@lru_cache(maxsize=32768)
def eligible(M):
    E=[SB[511]]+[0]*9
    for v in M:
        b=SB[v]&BIG
        j=1
        while b:
            old=E[j]
            E[j]=old|b
            b&=old
            j+=1
    # E[k-1] now includes small holes, which all have >=9 placements.
    return tuple(v|SMALL for v in E)

def anchor_test(m,X):
    ds=[[dif(m,a,b) for b in X] for a in X]
    R={}
    for i,row in enumerate(ds):
        for j,h in enumerate(row):
            if i!=j: R[h]=R.get(h,0)|(1<<i)
    E=eligible(tuple(sorted(v for v in R.values() if v.bit_count()>=2)))
    viable=[]
    for k in range(2,10):
        exact=E[k-1]&BIG&~(E[k] if k<9 else 0)
        if exact and k*E[k-1].bit_count()-4*(k-1)>=513:
            viable.append((k,exact))
    if not viable: return False,False
    tried=set()
    for k,exact in viable:
        while exact:
            u=exact&-exact; exact-=u
            a=u.bit_length()-1
            if k*E[k-1].bit_count()-((k-1)<<a.bit_count())<513: continue
            i=(a&-a).bit_length()-1
            J=tuple(j for j in range(9) if i==j or R[ds[i][j]]&a==a)
            assert len(J)==k
            if J in tried: continue
            tried.add(J)
            # After sending point i of the anchor to zero, its blocks
            # are D-x_j, j in J. Count their eligible holes only once.
            count=0
            for z,j in enumerate(J):
                fresh=E[k-1]
                for b in J[:z]: fresh &= ~SB[R[ds[j][b]]]
                count+=fresh.bit_count()
            if count>=513: return True,True
    return True,False
''')
exec(compile(extra.read_text(), str(extra), "exec"), globals())

positive=[]
rawpoints=set()
totals=Counter()
for tag,root in roots(7):
    count=Counter()
    def visit(m,X,d):
        coarse,union=anchor_test(m,X)
        count[d,"all"]+=1
        count[d,"coarse"]+=int(coarse)
        count[d,"union"]+=int(union)
        if union:
            if d: positive.append((tag,(m,X)))
            else: rawpoints.add((m,tuple(sorted(v[-1] for v in X))))
        # A failed bound is for this stratum only; still visit every wall.
    arrange(root,2,visit)
    totals.update(count)
    print("seven-edge template",tag,sorted(count.items()),flush=True)
points=sorted({(m,affine(m,D)) for m,D in rawpoints})
with open("nine_seven3.pkl","wb") as f:
    pickle.dump((positive,points),f)
print("seven-edge totals:",sorted(totals.items()))
print("surviving positive-dimensional strata / affine point models:",len(positive),len(points))
print("surviving point models by modulus:",sorted(Counter(m for m,D in points).items()))
```
