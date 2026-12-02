```python
from functools import cache
from itertools import product, combinations, combinations_with_replacement
from math import comb, prod, gcd, lcm
from fractions import Fraction as Q
from collections import Counter

@cache
def G(q,n,k):
    if k<0 or k>n: return 0
    if k==0 or k==n: return 1
    return G(q,n-1,k-1)+q**k*G(q,n-1,k)

@cache
def edge(e,last=False):
    n=e-int(last)
    return tuple((-1)**(e+1+j)*comb(n-j,j) for j in range(n//2+1))

def add(f,g,c=1):
    for j,z in enumerate(g): f[j]+=c*z

def madd(f,g,h,c=1):
    for i,y in enumerate(g):
        for j,z in enumerate(h): f[i+j]+=c*y*z

@cache
def remainders(q,b):
    D=Counter()
    for v in product(*(range(k+1) for k in b)):
        D[tuple(sorted(x for x in v if x))]+=prod(G(q,n,k) for n,k in zip(b,v))
    return [(v,sum(b)-sum(v),s) for v,s in D.items()]

@cache
def B(q,D,b):
    r=D+sum(b)
    ans=list(edge(r,True)); group={}
    for v,Y,s in remainders(q,b):
        for h in range(D+1):
            e=D-h+Y
            if not 0<e<r: continue
            if e not in group: group[e]=[0]*((r-e-1)//2+1)
            add(group[e],B(q,h,v),s*G(q,D,h)*q**(h*Y))
    for e,g in group.items(): madd(ans,edge(e),g)
    return tuple(ans)

@cache
def C(q,D,b):
    ans=list(B(q,D,b))
    for u in range(1,D+1): madd(ans,edge(u),B(q,D-u,b),-G(q,D,u))
    return tuple(ans)

def affine(q,d,b):
    c0,c1,c2,c3=(C(q,d-j,b) for j in range(4))
    a=list(c0); madd(a,edge(3),c3)
    p,l,i=([0]*len(a) for _ in range(3))
    add(p,c1); madd(p,edge(2),c3)
    madd(l,edge(2),c2); madd(l,edge(2),c3)
    add(i,c2); add(i,c3)
    return tuple(map(tuple,(a,p,l,i))),c0

def specialize(rows,p,L,I):
    return tuple(a+b*p+c*L+d*I for a,b,c,d in zip(*rows))

def expand(g,n):
    h=[0]*(n+1)
    for j,c in enumerate(g):
        for k in range(n-2*j+1): h[j+k]+=c*comb(n-2*j,k)
    return tuple(h)

def direct_binary(d,b,K):
    atoms=set(K); offset=d
    for n in b:
        atoms.update((v<<offset)|w for v in range(1,1<<n) for w in range(1<<d))
        offset+=n
    spans={frozenset({0})}
    for v in sorted(atoms):
        spans.update([S.union(u^v for u in S) for S in spans if v not in S])
    flats=sorted(sum(1<<u for u in S) for S in spans)
    dim=[s.bit_count().bit_length()-1 for s in flats]
    below,above=[0]*len(flats),[0]*len(flats)
    for t,T in enumerate(flats):
        for s in range(t):
            if flats[s]&T==flats[s]:
                below[t]|=1<<s
                above[s]|=1<<t
    def bits(S):
        while S:
            bit=S&-S
            yield bit.bit_length()-1
            S-=bit
    H=[[0]*max(1,e) for e in dim]; H[0][0]=1
    for s in range(len(flats)):
        mu={s:1}
        for t in bits(above[s]):
            e=dim[t]-dim[s]
            numer=[0]*(e+1)
            for u in bits(below[t] & (above[s] | (1<<s))):
                numer[dim[u]-dim[s]]+=mu[u]
            mu[t]=numer[e]=-sum(numer)
            c=0
            for j in range(e):
                c-=(-1)**e*numer[j]
                for i,z in enumerate(H[s]): H[t][i+j]+=c*z
            assert c==(-1)**e*mu[t]
    return len(flats),tuple(H[-1])

K={1,2,3,4,5}
lines={frozenset((a,b,a^b)) for a,b in combinations(range(1,8),2)}
sizes=[len(K&l) for l in lines if len(K&l)>=2]
rows,_=affine(2,3,(1,2))
gam=specialize(rows,len(K),len(sizes),sum(sizes))
nf,H=direct_binary(3,(1,2),K)
assert H==expand(gam,5)
print("independent direct inversion q=2 d=3 b=(1,2) K=",sorted(K),
      "(p,L,I)=", (len(K),len(sizes),sum(sizes)),
      "flats, Gamma, H*:",nf,gam,H,flush=True)

def vertices(q):
    N=q*q+q+1
    triples=list(combinations(range(q+2),3))
    out=[]
    for p in range(3,N+1):
        m1=(q+1)*p; m2=p*(p-1)+m1; z=set()
        for a,b,c in triples:
            den=(b-a)*(c-b)*(c-a)
            A=(c-b)*(m2-(b+c)*m1+b*c*N)
            Bv=-(c-a)*(m2-(a+c)*m1+a*c*N)
            Cv=(b-a)*(m2-(a+b)*m1+a*b*N)
            if min(A,Bv,Cv)<0: continue
            L=den*N-(A if a<2 else 0)-(Bv if b<2 else 0)
            I=den*m1-(A if a==1 else 0)-(Bv if b==1 else 0)
            g=gcd(den,gcd(L,I))
            z.add((p,L//g,I//g,den//g))
        assert z
        out.extend(sorted(z))
    return out

# Use Qhull only to propose a small subset and edges. Certify the
# compression exactly, independently of any floating-point predicates:
# on each integer p-slice, the segments are inside conv(subset), and
# their cross-section polygon must contain EVERY original vertex.
def hull2(pts):
    pts=sorted(set(pts))
    if len(pts)<3: return pts
    def half(seq):
        h=[]
        for t in seq:
            while len(h)>=2 and cross(h[-2],h[-1],t)<=0: h.pop()
            h.append(t)
        return h
    return half(pts)[:-1]+half(reversed(pts))[:-1]

def cross(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

def compress(q):
    import numpy as np
    from scipy.spatial import ConvexHull, QhullError
    V=vertices(q)
    S=lcm(*(k for p,l,i,k in V))
    pts=[(p,l*(S//k),i*(S//k)) for p,l,i,k in V]
    P={}
    for p,l,i in pts: P.setdefault(p,[]).append((l,i))
    try:
        H=ConvexHull(np.array([(p,l/S,i/S) for p,l,i in pts]))
    except QhullError:
        return V,V
    E={tuple(sorted((int(a),int(b)))) for face in H.simplices
       for a,b in combinations(face,2)}
    U=[V[int(i)] for i in H.vertices]
    edges=[tuple(sorted((pts[a],pts[b]))) for a,b in E]
    for p,pp in P.items():
        cuts=[]
        for (u,l,i),(v,h,j) in edges:
            if u==v==p:
                cuts.extend(((l,i),(h,j)))
            elif u<=p<=v:
                cuts.append((Q((v-p)*l+(p-u)*h,v-u),
                             Q((v-p)*i+(p-u)*j,v-u)))
        h=hull2(cuts)
        if not h: return V,V
        if len(h)==1:
            ok=all(z==h[0] for z in pp)
        elif len(h)==2:
            a,b=sorted(h)
            ok=all(a<=z<=b and cross(a,b,z)==0 for z in pp)
        else:
            # Convert halfplane inequalities to integer coefficients once.
            eq=[]
            for a,b in zip(h,h[1:]+h[:1]):
                A,B,C=a[1]-b[1],b[0]-a[0],a[0]*b[1]-a[1]*b[0]
                k=lcm(A.denominator,B.denominator,C.denominator)
                eq.append((int(A*k),int(B*k),int(C*k)))
            ok=all(A*l+B*i+C>=0 for l,i in pp for A,B,C in eq)
        if not ok: return V,V
    return V,U

def ev(f,n,d):
    a=f[-1]; h=1
    for v in f[-2::-1]:
        h*=d; a=h*v-n*a
    return a

@cache
def mesh(res,lo,hi):
    return tuple(sorted({Q((res+i)*2**max(e,0),res*2**max(-e,0))
              for e in range(lo,hi+1) for i in range(res)}))

def separators(f,g):
    m=len(f)-1
    assert min(f[0],g[0],f[-1],g[-1])>0
    for res,lo,hi in ((4,-25,12),(16,-40,20),(64,-70,32)):
        runs=[]
        for t in mesh(res,lo,hi):
            a=ev(f,t.numerator,t.denominator)
            b=ev(g,t.numerator,t.denominator)
            s=(1 if a>0 else -1) if a*b>0 else 0
            if not runs or runs[-1][0]!=s: runs.append((s,[]))
            runs[-1][1].append(t)
        ans=[]
        for s,ts in runs:
            if s==(-1)**(len(ans)+1):
                ans.append(ts[len(ts)//2])
                if len(ans)==m-1: return tuple(ans)
    return None

def minimum(row,U):
    a,b,c,d=row
    best=None; den=1
    for p,l,i,k in U:
        z=(a+b*p)*k+c*l+d*i
        if best is None or z*den<best*k: best,den,who=z,k,(p,l,i,k)
    return Q(best,den),who

@cache
def branches(n):
    return tuple(b for k in (2,3)
                 for b in combinations_with_replacement(range(1,n),k)
                 if sum(b)==n)

for q in (2,3,4,5,8,11,16):
    V,U=compress(q)
    N=q*q+q+1; counts=Counter(); worst=first=None
    for r in range(9,22):
        for d in range(3,min(7,r-2)+1):
            for b in branches(r-d):
                rows,empty=affine(q,d,b)
                full=specialize(rows,N,N,(q+1)*N)
                sep=separators(empty,full)
                counts["tuples"]+=1
                if sep is None:
                    counts["no endpoint separators"]+=1
                    if first is None: first=("endpoints",r,d,b)
                    continue
                evals=[tuple(v[0] for v in rows)]
                evals.extend(tuple((-1)**j*ev(v,t.numerator,t.denominator)
                                   for v in rows) for j,t in enumerate(sep,1))
                evals.append(tuple(v[-1] for v in rows))
                mins=[minimum(row,U) for row in evals]
                if counts["tuples"]==1:
                    assert [z for z,_ in mins]==[minimum(row,V)[0] for row in evals]
                counts["minimizations"]+=len(mins)
                for z,w in mins:
                    counts["min p=3" if w[0]==3 else
                           "min p=N" if w[0]==N else "interior min"]+=1
                val=min(z for z,_ in mins)
                if worst is None or val<worst: worst=val
                if val<=0:
                    counts["failed tuples"]+=1
                    if first is None: first=("margin",r,d,b,sep,mins)
    print("q, projected vertices, certified support, counts, smallest cleared margin, first failure:",
          q,len(V),len(U),dict(counts),worst,first,flush=True)
    B.cache_clear(); C.cache_clear(); remainders.cache_clear()
```
