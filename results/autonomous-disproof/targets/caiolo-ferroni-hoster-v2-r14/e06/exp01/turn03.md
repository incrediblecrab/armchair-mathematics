```python
from functools import cache
from fractions import Fraction
from itertools import combinations
from math import comb
from hashlib import sha256

def rk(a,b):
    return min(3,min(2,a)+b)

def cyclic(a,b):
    r=rk(a,b)
    return (not a or rk(a-1,b)==r) and (not b or rk(a,b-1)==r)

@cache
def H(a,b):
    if a and rk(a-1,b)<rk(a,b):
        return H(a-1,b)
    if b and rk(a,b-1)<rk(a,b):
        return H(a,b-1)
    if not a+b:
        return (1,)
    q=a+b-rk(a,b)
    p=[0]*q+[(-1)**q]
    for i in range(a+1):
        for j in range(b+1):
            if (i,j)!=(a,b) and cyclic(i,j):
                d=q-i-j+rk(i,j)
                m=comb(a,i)*comb(b,j)
                for s,c in enumerate(step(i,j,d)):
                    p[s]+=m*c
    assert p.pop()==0 and p==p[::-1]
    return tuple(p)

@cache
def step(i,j,d):
    p=H(i,j)
    s=0
    out=[]
    for t in range(len(p)+d):
        if t<len(p): s+=p[t]
        if t>d: s-=p[t-d-1]
        out.append(s if d%2 else -s)
    return tuple(out)

def gamma(p):
    v=list(p)
    L=len(v)-1
    g=[]
    for j in range(L//2+1):
        g.append(v[j])
        for t in range(L-2*j+1):
            v[j+t]-=g[-1]*comb(L-2*j,t)
    assert not any(v)
    return tuple(g)

G={(n,k):gamma(H(k,n-k)) for n in range(10,41) for k in (0,*range(3,n))}
payload="\n".join(f"{n}:{k}:"+",".join(map(str,g)) for (n,k),g in sorted(G.items()))
assert sha256(payload.encode()).hexdigest()=="39107b8a442ec0656672daf821908534e16bc0229325efcf3b137e32155f329e"

def flats10(blocks):
    E=1023
    B=[sum(1<<i for i in b) for b in blocks]
    def primal(s):
        return min(s.bit_count(),2) if s.bit_count()<=2 or any(s&b==s for b in B) else 3
    r=[s.bit_count()-3+primal(E^s) for s in range(E+1)]
    return {s:r[s] for s in range(E+1)
            if all(r[s]<r[s|(1<<i)] for i in range(10) if not (s>>i)&1)}

def flag_counts(R):
    bottom=min(R)
    top=max(R)
    rows={bottom:{0:1}}
    for t in sorted(R):
        if t==bottom: continue
        row={}
        bit=0 if t==top else 1<<(R[t]-1)
        w=(t-1)&t
        while True:
            if w in rows:
                for m,count in rows[w].items():
                    row[m|bit]=row.get(m|bit,0)+count
            if w==0: break
            w=(w-1)&t
        rows[t]=row
    return rows[top]

def direct_kernel(R):
    # For each fixed s, build mu(s,t) on actual flats in increasing mask order.
    top=max(R)
    h={top:(1,)}
    for s in sorted(R,reverse=True):
        if s==top: continue
        mu={0:1}
        out=[0]*(R[top]-R[s])
        outside=top^s
        ds=[]
        v=outside
        while v:
            if (s|v) in R: ds.append(v)
            v=(v-1)&outside
        for v in reversed(ds):
            t=s|v
            d=R[t]-R[s]
            numer=[0]*(d+1)
            w=(v-1)&v
            while True:
                if w in mu:
                    numer[R[s|w]-R[s]]+=mu[w]
                if not w: break
                w=(w-1)&v
            mu[v]=numer[d]=-sum(numer)
            sign=(-1)**d
            acc=0
            for j in range(d):
                acc-=sign*numer[j]
                for i,c in enumerate(h[t]):
                    out[j+i]+=acc*c
            assert acc==sign*numer[d]
        h[s]=tuple(out)
    return h[min(R)]

B=[(0,1,2,3),(0,4,9),(0,5,8),(0,6,7),(1,4,8),(1,9,7),(1,5,6),
   (2,4,7),(2,8,6),(2,9,5),(3,4,6),(3,7,5),(3,8,9)]
pairs=[p for b in B for p in combinations(sorted(b),2)]
assert len(set(pairs))==len(pairs)
R=flats10(B)
f,f0,f3,f4=map(flag_counts,(R,flats10([]),flats10([(0,1,2)]),flats10([B[0]])))
assert set(f)==set(range(64))
assert all(f[m]==f4[m]+12*(f3[m]-f0[m]) for m in f)
hp=direct_kernel(R)
assert gamma(hp)==(68,5414,25812,7635)
print("Explicit n=10 packing: flats, verified flag entries, kernel H* ascending:",
      len(R),len(f),hp,flush=True)

@cache
def vertices(n):
    rows=[]
    for k in range(3,n):
        P=comb(n,2)-comb(k,2)
        Q=comb(n-k,2)
        sizes=range(3,min(k,n-k+1)+1)
        rows.append((k,0,0,0,0,1))
        for i in sizes:
            a,b=comb(i,2),comb(i-1,2)
            cap=min(Fraction(P,a),Fraction(Q,b))
            rows.append((k,i,cap.numerator,0,0,cap.denominator))
            for j in sizes:
                if j<=i: continue
                c,e=comb(j,2),comb(j-1,2)
                D=a*e-b*c
                u,w=P*e-Q*c,Q*a-P*b
                assert D>0
                if u>0 and w>0:
                    rows.append((k,i,u,j,w,D))
    return rows

@cache
def evals(n,t):
    def at(g):
        if t is None:
            return (-1)**(len(g)-1)*g[-1]
        p,q=t.numerator,t.denominator
        v=g[-1]
        power=1
        for c in reversed(g[:-1]):
            power*=q
            v=power*c-p*v
        return v
    return {k:at(G[n,k]) for k in (0,*range(3,n))}

def certified(n,t,sgn):
    # Demand not merely the correct sign, but >= 1/16 of uniform magnitude.
    raw=evals(n,t)
    base=sgn*raw[0]
    if base<=0: return False
    V={k:sgn*v for k,v in raw.items()}
    delta={k:v-base for k,v in V.items()}
    return all(16*(D*V[k]+u*delta[i]+w*delta[j])>=D*base
               for k,i,u,j,w,D in vertices(n))

# No root approximations or numerical choices: deterministic ordered rational grid.
def sweep(n,M):
    d=len(G[n,0])-1
    chosen=[Fraction(0)]
    assert certified(n,chosen[0],1) and certified(n,None,(-1)**d)
    for e in range(-50,9):
        for a in range(M,2*M):
            t=Fraction(a,M)*Fraction(2)**e
            if certified(n,t,(-1)**len(chosen)):
                chosen.append(t)
                if len(chosen)==d:
                    return chosen+[None]
    return None

result=[]
for n in range(10,41):
    for M in (2,4,8,16,32):
        ts=sweep(n,M)
        if ts is not None: break
    if ts is None:
        print("Grid gap",n,flush=True)
        continue
    assert all(t<u for t,u in zip(ts[:-2],ts[1:-1]))
    result.append((n,M,len(ts)))
    if n in (10,20,30,40):
        print("Exact grid, n, M, separating t for Gamma(-t):",n,M,
              [str(t) if t is not None else "infinity" for t in ts],flush=True)
print("n, coarsest tested M, number of certified signs:",result)
print("Total largest-block LP vertices across n, including zero vertices:",
      sum(len(vertices(n)) for n in range(10,41)))
```
