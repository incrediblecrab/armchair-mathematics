```python
from math import comb
from functools import lru_cache
from random import Random
from collections import Counter
from time import monotonic

@lru_cache(120000)
def B(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def arm(g,a,b,c,A,Bb,C,s,K,width):
    # A,Bb,C count copies omitting vertex 4. Only i+j of the s
    # selected outer sinks lie on inactive copies; all others are active.
    f,l,r = a-A,b-Bb,c-C
    H = f+l+r
    rows = [[0]*(H+1) for _ in range(3)]
    for i in range(A+1):
        for j in range(Bb+1):
            s0 = s-i-j
            if not 0 <= s0 <= f+l:
                continue
            Z = s0+r
            wt = B(A,i)*B(Bb,j)
            U = s if g==1 else min(s,a)
            low,high = max(0,K-1-Z),min(U,K+1)
            if low>high:
                continue
            E = {}
            for v in range(low,high+1):
                if g==1:
                    E[v] = wt*B(s,v)*B(f+l,s0)
                else:
                    # w endpoint vertices use inactive full copies whose
                    # outer sink was chosen; the other v-w force active sinks.
                    E[v] = wt*sum(B(i,w)*B(f,v-w)*B(f+l-v+w,s0-v+w)
                                  for w in range(max(0,v-f),min(i,v)+1))
            for row,k in zip(rows,(K,K-1,K+1)):
                for t in range(max(0,k-high),min(Z,k-low)+1):
                    row[t] += B(Z,t)*E[k-t]
    return [int.from_bytes(b''.join(x.to_bytes(width,'little') for x in row),'little')
            for row in rows]

def extract(g,a,b,c,h,s,K,u,R):
    H = a+b+c-h
    bound = 34**a*(13 if g==1 else 8)**(b+c)
    width = (bound.bit_length()+7)//8
    accum = [0]*5
    for A in range(min(h,a)+1):
        for Bb in range(max(0,h-A-c),min(h-A,b)+1):
            C = h-A-Bb
            w = B(a,A)*B(b,Bb)*B(c,C)
            L = arm(g,a,b,c,A,Bb,C,s,K,width)
            V = arm(g,a,c,b,A,C,Bb,u,R,width)
            for k,(i,j) in enumerate(((0,0),(1,0),(2,0),(0,1),(0,2))):
                accum[k] += w*L[i]*V[j]
    # The bound exceeds every individual coefficient, so integer
    # multiplication performs exact convolution without inter-digit carries.
    out = []
    for p in accum:
        data = p.to_bytes(width*(2*H+1),'little')
        out.append([int.from_bytes(data[i:i+width],'little') for i in range(0,len(data),width)])
    return out

# Independently verify the complementary formula, including both neighboring
# outer-slice probes, on all marker fibers for one copy of each factor.
from itertools import product
for g in (1,2):
    T = Counter({(0,)*6:1})
    for lo,hi in ((1,7),(1 if g==1 else 2,5),(3,7 if g==1 else 6)):
        new = Counter()
        for bits in product(range(2),repeat=hi-lo+1):
            e = [0]*8
            e[lo:hi+1] = bits
            if any(e[i]>e[j] for i in range(lo,hi+1) if i%2
                   for j in (i-1,i+1) if lo<=j<=hi):
                continue
            key = (e[4],e[2],e[1]+e[3],e[6],e[5]+e[7],e[3]+e[5])
            for v,n in T.items():
                new[tuple(x+y for x,y in zip(v,key))] += n
        T = new
    for H,s,K,u,R in {v[:-1] for v in T}:
        vals = extract(g,1,1,1,3-H,s,K,u,R)
        for row,(k,r) in zip(vals,((K,R),(K-1,R),(K+1,R),(K,R-1),(K,R+1))):
            assert row == [T[H,s,k,u,r,q] for q in range(2*H+1)]
    print("complement extraction verified",g,len(T),flush=True)

rng = Random(783012)
def choose(n):
    return rng.choice((0,min(1,n),n//2,max(0,n-1),n,rng.randrange(n+1),rng.randrange(n+1)))
def run():
    for h in (0,1,2,3,5,8,12):
        start = monotonic()
        counts = Counter()
        best = {}
        for case in range(1200):
            if case and monotonic()-start>28:
                break
            g = 1+case%2
            n = rng.choice((17,25,32,49,64,96,128) if h<=5 else (21,31,45,63,80))
            a = rng.choice((0,1,n//3,choose(n),rng.randrange(n+1)))
            b = choose(n-a)
            c = n-a-b
            H = n-h
            s,u = choose(a+b),choose(a+c)
            def marker(b,c,s):
                end = min(s,a if g==2 else a+b)
                inner = min(H,s+c)
                return rng.choice((choose(end+inner),choose(end)+choose(inner),
                                   (end+inner)//2,rng.randrange(end+inner+1)))
            K,R = marker(b,c,s),marker(c,b,u)
            pars = (g,(a,b,c),H,s,K,u,R)
            Q,L0,L1,R0,R1 = extract(g,a,b,c,h,s,K,u,R)
            counts["draws"]+=1
            nz = [q for q,x in enumerate(Q) if x]
            if nz:
                counts["nonempty central"]+=1
                if len(nz)!=nz[-1]-nz[0]+1:
                    print("GAP",pars,Q,flush=True); return
            for j,X,Y,Z in ((4,Q[:-2],Q[1:-1],Q[2:]),(2,L0,Q,L1),(6,R0,Q,R1)):
                for idx,(x,y,z) in enumerate(zip(X,Y,Z)):
                    if x and z:
                        q = idx+(j==4)
                        p,d = y*y,x*z
                        counts[j]+=1
                        if p<d:
                            print("FAIL",pars,"direction",j,"q",q,"triple",(x,y,z),
                                  "determinant",p-d,"central slice",Q,flush=True); return
                        if p==d:
                            counts["equality"]+=1
                        if j not in best or p*best[j][1]<d*best[j][0]:
                            best[j] = (p,d,pars,q)
                        if j==4 and p*q*(2*H-q)<d*(q+1)*(2*H-q+1):
                            counts["below binomial curvature"]+=1
        print("inactive h",h,dict(counts),"min ratio floors at scale 10^6, case, q",
              {j:(10**6*p//d,pars,q) for j,(p,d,pars,q) in best.items()},flush=True)
run()
```
