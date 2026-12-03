```python
from itertools import combinations as C, combinations_with_replacement as CR
from functools import lru_cache
from collections import Counter
from math import gcd
from time import monotonic

def parts(n,k,lo=1):
    if not k:
        if not n: yield ()
    else:
        for i in range(lo,n//k+1):
            for p in parts(n-i,k-1,i): yield (i,)+p

def templates():
    for c,o in [(0,1),(1,3),(2,3),(1,4),(1,5),(1,6)]:
        for p in parts(9-c*o,3):
            if c and max(p)>o: continue
            L=(o,)*c+p
            R=[]
            for j,l in enumerate(L):
                for i in range(l):
                    a=[0]*(len(L)-1+int(not c))
                    if not c: a[0]=i
                    if j: a[j-1+int(not c)]=1
                    R.append(tuple(a)+(i%o,))
            # A primary step is always the difference of adjacent
            # labels in a nonsingleton strand.
            b=next(sum(L[:j]) for j,l in enumerate(L) if l>=2)
            yield (c,o,p),o,tuple(R),b

def sub(m,a,b):
    return tuple(x-y for x,y in zip(a[:-1],b[:-1]))+((a[-1]-b[-1])%m,)

def eg(a,b):
    if not b: return abs(a),1 if a>=0 else -1,0
    g,x,y=eg(b,a%b)
    return g,y,x-a//b*y

@lru_cache(maxsize=16384)
def directions(v):
    d=len(v)
    U=[tuple(int(i==j) for i in range(d)) for j in range(d)]
    a=v[0]
    if a<0: a=-a; U[0]=tuple(-x for x in U[0])
    for j in range(1,d):
        b=v[j]
        if b:
            g,s,t=eg(a,b); u,w=U[0],U[j]
            U[0]=tuple(s*x+t*y for x,y in zip(u,w))
            U[j]=tuple((-b//g)*x+(a//g)*y for x,y in zip(u,w))
            a=g
    assert a==1
    return tuple(U)

@lru_cache(maxsize=32768)
def factors(m,h):
    v=h[:-1]; c=h[-1]
    g=gcd(*v)
    if not g: return ()
    if next(x for x in v if x)<0: v=tuple(-x for x in v); c=-c
    v=tuple(x//g for x in v)
    q=m*g
    out=[]
    for j in range(g):
        z=(j*m-c)%q; t=gcd(z,q)
        out.append((v,z//t,q//t))
    return tuple(out)

def cut(m,X,H):
    v,z,q=H
    U=directions(v)
    M=m*q//gcd(m,q)
    Y=[tuple(sum(a*b for a,b in zip(u,r)) for u in U) for r in X]
    B=[(r[-1]*(M//m)+y[0]*z*(M//q))%M for y,r in zip(Y,X)]
    g=gcd(M,*B)
    return M//g,tuple(y[1:]+(b//g,) for y,b in zip(Y,B))

def det(A):
    if not A: return 1
    if len(A)==1: return A[0][0]
    if len(A)==2: return A[0][0]*A[1][1]-A[0][1]*A[1][0]
    return sum((-1)**i*x*det([r[:i]+r[i+1:] for r in A[1:]])
               for i,x in enumerate(A[0]) if x)

@lru_cache(maxsize=8192)
def wedges(V):
    d=len(V[0])
    W={I:det([V[i] for i in I]) for I in C(range(9),d)}
    g=gcd(*W.values())
    if next(x for x in W.values() if x)<0: g=-g
    W={I:x//g for I,x in W.items()}
    J=tuple(tuple((i,(-1)**k*W[T[:k]+T[k+1:]]) for k,i in enumerate(T)
                  if W[T[:k]+T[k+1:]]) for T in C(range(9),d+1))
    return tuple(W.values()),J

def key(m,X):
    W,J=wedges(tuple(r[:-1] for r in X))
    T=tuple(sum(a*X[i][-1] for i,a in row)%m for row in J)
    g=gcd(m,*T)
    return W,m//g,tuple(t//g for t in T)

def differences(m,X):
    R={}
    for i,a in enumerate(X):
        for j,b in enumerate(X):
            if i!=j:
                t=sub(m,a,b)
                R[t]=R.get(t,0)|(1<<i)
    return R

def walls(m,X):
    S=set()
    for a,b in CR(X,2):
        S.add(tuple(x+y for x,y in zip(a[:-1],b[:-1]))+((a[-1]+b[-1])%m,))
    return set(H for a,b in C(sorted(S),2) if a[:-1]!=b[:-1]
               for H in factors(m,sub(m,b,a)))

def subbits(a):
    s=a; v=1
    while s:
        v|=1<<s; s=(s-1)&a
    return v
SB=tuple(map(subbits,range(512)))
SM=1+sum(1<<(1<<i) for i in range(9))
BIG=SB[-1]^SM
@lru_cache(maxsize=8192)
def levels(M):
    E=[SB[-1]]+[0]*9
    for v in M:
        b=SB[v]&BIG; j=1
        while b:
            old=E[j]; E[j]|=b; b&=old; j+=1
    return tuple(e|SM for e in E)

def passes(m,X,R):
    E=levels(tuple(sorted(v for v in R.values() if v.bit_count()>=2)))
    for k in range(2,10):
        count=E[k-1].bit_count()
        if k*count-4*(k-1)<513: continue
        exact=E[k-1]&BIG&~(E[k] if k<9 else 0)
        tried=set()
        while exact:
            u=exact&-exact; exact-=u; a=u.bit_length()-1
            if k*count-(k-1)*(1<<a.bit_count())<513: continue
            i=(a&-a).bit_length()-1
            J=tuple(j for j in range(9) if i==j or R[sub(m,X[i],X[j])]&a==a)
            assert len(J)==k
            if J in tried: continue
            tried.add(J); z=0
            for l,j in enumerate(J):
                fresh=E[k-1]
                for b in J[:l]: fresh &= ~SB[R[sub(m,X[j],X[b])]]
                z+=fresh.bit_count()
            if z>=513: return True
    return False

def linecanon(m,X):
    # Minimal presentation in Z x C_m, modulo translation, reversing
    # the free generator, changing its torsion lift, and torsion units.
    best=None
    for sign in (-1,1):
        for a,b in X:
            T=[((y-a)*sign,(z-b)%m) for y,z in X]
            if min(y for y,z in T)<0: continue
            f=gcd(*(y for y,z in T))
            T=[(y//f,z) for y,z in T]
            g=w=0
            for y,z in T:
                G,s,t=eg(g,y); w=(s*w+t*z)%m; g=G
            assert g==1
            T=[(y,(z-y*w)%m) for y,z in T]
            f=gcd(m,*(z for y,z in T)); M=m//f
            T=[(y,z//f) for y,z in T]
            for u in range(M):
                if gcd(u,M)!=1: continue
                for j in range(M):
                    A=(M,tuple(sorted((y,(u*z+j*y)%M) for y,z in T)))
                    if best is None or A<best: best=A
    return best

start=monotonic()
total=Counter(); lines=set(); higher=[]
for tag,m0,X0,si in templates():
    # For a fixed secondary edge, grow only its own difference class.
    # A two-dimensional flat needs just one more cut to reach a line:
    # group equal primitive hyperplanes before descending on that cut.
    scopes={}; rootR=differences(m0,X0)
    zero=tuple(0 for _ in X0[0])
    s0=sub(m0,X0[si+1],X0[si])
    used={s0,sub(m0,zero,s0)}
    for ii,jj in C(range(9),2):
        t0=sub(m0,X0[ii],X0[jj])
        if t0 in used: continue
        used.update((t0,sub(m0,zero,t0)))
        seen=set()
        def seek(m,X):
            if len(set(X))<9: return
            d=len(X[0])-1
            id_=key(m,X)
            if id_ in seen: return
            seen.add(id_)
            zero=(0,)*len(X[0])
            s=sub(m,X[si+1],X[si]); t=sub(m,X[ii],X[jj])
            ns=sub(m,zero,s)
            if s==ns or t in (s,ns): return
            R=differences(m,X)
            # Specialization cannot reduce a difference-class size while
            # the nine labelled points remain distinct.
            if R[s].bit_count()>6: return
            base=R[t]
            if base.bit_count()>=6:
                scopes[id_]=(m,X); return
            if d==1: return
            candidates={}
            for v,mask in R.items():
                if mask&~base:
                    for H in factors(m,sub(m,v,t)):
                        candidates[H]=candidates.get(H,base)|mask
            for H,mask in candidates.items():
                if d>2 or mask.bit_count()>=6:
                    seek(*cut(m,X,H))
        seek(m0,X0)
    seen=set(); counts=Counter()
    def refine(m,X):
        if len(set(X))!=9: return
        d=len(X[0])-1; id_=key(m,X)
        if id_ in seen: return
        seen.add(id_)
        R=differences(m,X)
        zero=(0,)*len(X[0])
        s=sub(m,X[si+1],X[si])
        if s==sub(m,zero,s) or R[s].bit_count()>6: return
        # A noninvolutory seven may specialize to an involution, so
        # do not use that condition to prune proper subflats.
        already7=any(mask.bit_count()>=7 and t!=sub(m,zero,t) for t,mask in R.items())
        counts[d,"examined"]+=1
        if not already7 and passes(m,X,R):
            counts[d,"pass"]+=1
            if d==1: lines.add(linecanon(m,X))
            else: higher.append((tag,m,X))
        if d>=2:
            for H in walls(m,X): refine(*cut(m,X,H))
    for obj in scopes.values(): refine(*obj)
    total.update(counts)
    print(tag,"scopes",sorted(Counter(len(X[0])-1 for m,X in scopes.values()).items()),
          "two-sum strata",sorted(counts.items()),"seconds",round(monotonic()-start,1),flush=True)
print("Positive-dimensional two-direction totals:",sorted(total.items()))
print("Canonical passing lines:",len(lines),"higher-dimensional passing strata:",len(higher))
from base64 import b85encode
from zlib import compress
payload=b85encode(compress(repr((sorted(lines),higher)).encode(),9)).decode()
print("Rebuild payload (base85/zlib/literal_eval), bytes:",len(payload))
if len(payload)<=12000: print(payload)
```
