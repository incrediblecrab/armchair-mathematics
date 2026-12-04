```python
from collections import Counter
from itertools import combinations
from functools import lru_cache
from time import monotonic
import random

# Literal substitution, rather than appending a continuation to a row:
# give each outer coordinate its own copy of an inner partition whose
# rows are labeled + or -. For an outer row with p pluses and m minuses
# its substituted row-count polynomial is A^p B^m. Distinct expanded
# rows still conflict. Drop rows wider than d or with Delta+sigma <= 0.
D=23
rng=random.Random(631605)
start=monotonic()
def key(Q):
    return tuple(sorted((p,m,v) for (p,m),v in Q.items() if v))
def reverse(Q):
    return {(m,p):v for (p,m),v in Q.items()}
def scc(n,kind):
    out=[0]*n
    for i,j in combinations(range(n),2):
        f=(2*(j-i)<=n) if kind in (0,1,2) else rng.randrange(2)
        a,b=(i,j) if f else (j,i)
        out[a]|=1<<b
        if (kind==1 and (j-i)%3==0) or (kind==2 and j==i+1) or (kind>3 and rng.randrange(4)==0):
            out[b]|=1<<a
    inc=[sum(1<<j for j in range(n) if (out[j]>>i)&1) for i in range(n)]
    def reaches(b,L):
        seen=todo=b & -b
        while todo and seen!=b:
            x=todo & -todo
            new=L[x.bit_length()-1] & b & ~seen
            todo=(todo^x)|new
            seen|=new
        return seen==b
    Q=Counter({(n,0):1})
    U=[0]*(1<<n)
    for b in range(1,1<<n):
        x=b&-b
        U[b]=U[b^x]|out[x.bit_length()-1]
        if reaches(b,out) and reaches(b,inc):
            Q[(U[b]&~b).bit_count(),b.bit_count()]+=1
    assert sum(v<<(n-p-m) for (p,m),v in Q.items())==1<<n
    return Q

outer={}; inner_templates={}
def add(Q,name,inner=False):
    for flip,R in enumerate((Q,reverse(Q))):
        k=key(R)
        outer.setdefault(k,(name,flip))
        if inner: inner_templates.setdefault(k,(name,flip))
for n in [1,2,3,4,5,6,7,8,9,10,11,13,15]:
    for j in range(5 if n<=7 else 3):
        add(scc(n,j),("scc",n,j),n<=9)
# Include actual cyclic packings, checking the literal masks first.
for n,d,reps in [
    (5,3,[(6,1)]),
    (9,5,[(169,2)]),
    (10,5,[(74,257),(98,9)]),
    (11,7,[(609,262),(101,274),(353,14),(201,518),(293,138),(117,258),(603,128)]),
    (15,7,[(22032,129),(12452,9),(18064,5)]),
    (18,7,[(213152,257),(165184,3)])]:
    rot=lambda x,k: ((x<<k)|(x>>(n-k)))&((1<<n)-1)
    rows=set((rot(a,k),rot(b,k)) for a,b in reps for k in range(n))
    assert all(not a&b and (a|b).bit_count()==d for a,b in rows)
    assert all(a&e or b&c for (a,b),(c,e) in combinations(rows,2))
    add(Counter((a.bit_count(),b.bit_count()) for a,b in rows),("cyclic",n,d))
for w in range(2,D+1):
    add({(w-1,1):2*w-1,(2*w-1,0):1},("tournament",w))

# Kronecker-encode x^(width) y^(number of minuses) without coefficient
# carries. Any intermediate represents a packing, so counts at width w
# are <=2^w. Overflow in the y exponent can only occur above width D.
bits=D+10
stride=(D+1)*bits
mask=(1<<((D+1)*stride))-1
def term(p,m): return 1<<((p+m)*stride+m*bits) if p+m<=D else 0
def poly(q): return sum(v*term(p,m) for p,m,v in q)
def times(a,b): return (a*b)&mask
def powers(a):
    t=[1]
    for _ in range(D):
        t.append(times(t[-1],a))
        if not t[-1]: break
    return t+[0]*(D+1-len(t))
inners={}
def label(K,vs,desc):
    A=sum(v*term(p,m) for (p,m,c),v in zip(K,vs))
    B=poly(K)-A
    if A and B:
        inners.setdefault((A,B),desc)
        inners.setdefault((B,A),("swap",desc))
for K,name in inner_templates.items():
    # A row type of multiplicity c can have any 0..c members labeled +.
    # Take every whole-type split for small templates, plus score/cost
    # thresholds and partial splits of a tied type in larger ones.
    if len(K)<=7:
        for i in range(1,2**len(K)-1):
            label(K,[c*int(i>>j&1) for j,(p,m,c) in enumerate(K)],(name,i))
    for slope in [-3,-1,-0.5,0,0.5,1,3]:
        ix=sorted(range(len(K)),key=lambda i:(K[i][0]-K[i][1]+slope*(K[i][0]+K[i][1]),i))
        vs=[0]*len(K)
        for j in ix:
            p,m,c=K[j]
            for v in set([1,(c+1)//2,c]):
                vs[j]=v
                label(K,vs,(name,slope,tuple(vs)))
            vs[j]=c

# Exact positive-part moment of each width layer via a digit convolution.
G={}
for w in range(1,D+1):
    for s in (-1,1):
        G[w,s]=sum(max(0,w-2*r+s)<<(bits*(w-r)) for r in range(w+1))
low=(1<<stride)-1; digit=(1<<bits)-1
best={}; seen=0
def score(F,desc):
    v=[0,0]
    for w in range(1,D+1):
        F>>=stride
        layer=F&low
        for i,s in enumerate((-1,1)):
            v[i]=2*v[i]+(((layer*G[w,s])>>(w*bits))&digit)
            if w>=3 and w%2:
                num=2*v[i]-s*(1<<w)
                if num>best.get((w,s),(-1,None))[0]:
                    best[w,s]=num,desc
                    if num>0 and num*num>w*4**w:
                        print("VERIFIABLE HIT",w,s,num,desc,flush=True)
                        raise SystemExit
O=list(outer.items())
for K,name in O: score(poly(K),("unsubstituted",name,K))
inputs=list(inners.items())
# Test the small, inexpensive inner labelings first.
rng.shuffle(inputs)
inputs.sort(key=lambda t: min((t[0][0]&-t[0][0]).bit_length(),
                               (t[0][1]&-t[0][1]).bit_length())//stride)
print("outer profiles",len(O),"inner labelings",len(inputs),flush=True)
for (A,B),name in inputs:
    aa,bb=powers(A),powers(B)
    @lru_cache(None)
    def layer(p,m):
        return times(aa[p],bb[m]) if max(p,m)<=D else 0
    for K,oname in O:
        F=sum(c*layer(p,m) for p,m,c in K)
        if F: score(F,(oname,name))
    seen+=1
    if monotonic()-start>235: break
print("exactly evaluated inner labelings",seen,flush=True)
for w in range(3,D+1,2):
    num,s,desc=max((best[w,s][0],s,best[w,s][1]) for s in (-1,1))
    print("width",w,"best",num,"/",1<<w,"branch",s,"construction",desc,flush=True)
```
