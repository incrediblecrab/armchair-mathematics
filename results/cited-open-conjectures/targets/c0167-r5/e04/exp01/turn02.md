```python
from itertools import permutations
from collections import Counter
from functools import lru_cache
from math import isqrt
import numpy as np

# In each clique designate one occupied mask as the anchor. All other
# occupied masks occur once; the anchor fills the clique to size N.
edges = ((0, 1), (0, 2), (1, 2))
ij = ((0, 0), (1, 1), (2, 2)) + edges
even = sum(1 << m for m in range(8) if m.bit_count() % 2 == 0)
locked = [s for s in range(1, 256) if s & even != even and s & (255 ^ even) != 255 ^ even]
states = [(s, e) for s in locked for e in range(8) if s >> e & 1]
ids = {x: i for i, x in enumerate(states)}
profiles = ((32, 1), (512, 1), (512, 8))
den = 1 << 27

def outer(x):
    return tuple(x[i]*x[j] for i, j in ij)

def negdef(M):
    a,b,c,d,e,f = M
    return (a < 0 and a*b > d*d and
            a*b*c+2*d*e*f-a*f*f-b*e*e-c*d*d < 0)

def negsemi(M):
    a,b,c,d,e,f = M
    return (max(a,b,c) <= 0 and a*b >= d*d and a*c >= e*e and b*c >= f*f
            and a*b*c+2*d*e*f-a*f*f-b*e*e-c*d*d <= 0)

def sign_changes(M):
    a,b,c,d,e,f = M
    last, n = 1, 0
    for v in (-(a+b+c), a*b+a*c+b*c-d*d-e*e-f*f,
              -a*b*c-2*d*e*f+a*f*f+b*e*e+c*d*d):
        if v:
            sig = 1 if v > 0 else -1
            n += sig != last
            last = sig
    return n

@lru_cache(None)
def connected(a,b,j):
    adj = [a << 2, b << 2, 0, 0, 0]
    for k in range(3):
        adj[k+2] = ((a >> k) & 1) + 2*((b >> k) & 1)
    for k,(x,y) in enumerate(edges):
        if j >> k & 1:
            adj[x+2] |= 1 << (y+2)
            adj[y+2] |= 1 << (x+2)
    seen = 1
    while True:
        t = seen
        for k in range(5):
            if seen >> k & 1:
                t |= adj[k]
        if t == seen:
            return t == 31
        seen = t

K, ww, unions, hamming = [], [], [], []
per_profile = {pr: [[], [], [], []] for pr in profiles}
for s,e in states:
    ms = [e]+[m for m in range(8) if m != e and s >> m & 1]
    E = tuple(e >> i & 1 for i in range(3))
    B = [tuple(m >> i & 1 for i in range(3)) for m in ms]
    u = [sum(b[i]-E[i] for b in B) for i in range(3)]
    K.append(tuple(sum((b[i]-E[i])*(b[j]-E[j]) for b in B)-2*E[i]*E[j]
                   for i,j in ij))
    ww.append(outer([u[i]+2*E[i] for i in range(3)]))
    unions.append(sum(1 << i for i in range(3) if any(b[i] for b in B)))
    hamming.append(sum((m^e).bit_count() for m in ms))
    for (N,h),(cl,inc,gram,ss) in per_profile.items():
        w = [N-len(ms)+1]+[1]*(len(ms)-1)
        z = np.sqrt(w)
        C, X = np.zeros((6,6)), np.zeros((6,3))
        k = len(ms)
        C[:k,:k] = np.outer(z,z)-np.eye(k)
        X[:k] = np.array(B)*z[:,None]*np.sqrt(h)
        cl.append(C)
        inc.append(X)
        gram.append(tuple(sum(n*b[i]*b[j] for n,b in zip(w,B)) for i,j in ij))
        ss.append(outer([N*E[i]+u[i] for i in range(3)]))

for pr in profiles:
    D = per_profile[pr]
    D[0],D[1] = np.array(D[0]),np.array(D[1])

def automorphisms(join):
    ed = {xy for k,xy in enumerate(edges) if join >> k & 1}
    out = []
    for p in permutations(range(3)):
        if {tuple(sorted((p[x],p[y]))) for x,y in ed} != ed or p == (0,1,2):
            continue
        mp = [sum(1 << p[i] for i in range(3) if m >> i & 1) for m in range(8)]
        out.append([ids[sum(1 << mp[m] for m in range(8) if s >> m & 1),mp[e]]
                    for s,e in states])
    return out

def verify_batch(selected, N,h,join):
    cl,inc,gram,ss = per_profile[N,h]
    P = np.zeros((3,3))
    bits = tuple(join >> k & 1 for k in range(3))
    for bit,(i,j) in zip(bits,edges):
        P[i,j] = P[j,i] = bit*h
    outcomes, flags = Counter(), []
    least_lower, least_upper, witness = None, None, None
    for start in range(0,len(selected),512):
        batch = selected[start:start+512]
        aa,bb = np.array(batch).T
        Q = np.zeros((len(batch),15,15))
        Q[:,:6,:6], Q[:,6:12,6:12], Q[:,12:,12:] = cl[aa],cl[bb],P
        Q[:,12:,:6], Q[:,12:,6:12] = inc[aa].transpose(0,2,1),inc[bb].transpose(0,2,1)
        # Numerical roots propose endpoints only. Certify the full-graph
        # eigenvalue counts at rational endpoints by integer inertia.
        roots = np.floor(den*np.linalg.eigvalsh(Q,UPLO="L")[:,-2:]).astype(np.int64)
        for (a,b),rr in zip(batch,roots):
            T = tuple(x+y for x,y in zip(gram[a],gram[b]))
            S = tuple(x+y for x,y in zip(ss[a],ss[b]))
            m = N*(N-1)+h*sum(T[:3])+h*h*sum(bits)
            def above(u):
                # For x=u/den>N-1 eliminate the two negative definite
                # shifted cliques. Independent port twins add only zeros.
                k = u+den
                d = k-N*den
                assert d > 0
                A,F,J = h*den**2*d, h*den**3, k*d
                M = [A*x+F*y for x,y in zip(T,S)]
                for i in range(3):
                    M[i] -= u*J
                    M[i+3] += bits[i]*h*den*J
                return sign_changes(M)
            t,L = map(int,rr)
            tl,th,Ll,Lh = t-2,t+3,L-2,L+3
            # Interlacing with K_N + K_N gives t >= N-1.
            floor = (N-1)*den
            ok = (th > floor and Lh > floor and above(th) < 2 and above(Lh) == 0
                  and (tl <= floor or above(tl) >= 2)
                  and (Ll <= floor or above(Ll) >= 1))
            if not ok:
                flags.append((states[a],states[b],"isolation"))
                continue
            low = m*den**2-Lh*(th+den)
            high = m*den**2-max(Ll,floor)*(max(tl,floor)+den)
            tag = '+' if low > 0 else '-' if high < 0 else '?'
            outcomes[tag] += 1
            if tag != '+':
                flags.append((states[a],states[b],m,low,high))
            least_lower = low if least_lower is None else min(least_lower,low)
            if least_upper is None or high < least_upper:
                least_upper,witness = high,(states[a],states[b])
    if witness:
        bounds = (least_lower*10**6//den**2, -((-least_upper*10**6)//den**2))
    else:
        bounds = None
    print((N,h), "survive",len(selected),"product signs",dict(outcomes),
          "minimum product gap in millionths",bounds,"upper witness",witness,
          "flags",len(flags),flags[:4],flush=True)

for join in (0,1,3,7):
    aut = automorphisms(join)
    chosen = {pr: [] for pr in profiles}
    total = persistent = 0
    limits = Counter()
    bits = tuple(join >> i & 1 for i in range(3))
    port = (0,0,0)+tuple(2*b for b in bits)
    for a,(sa,e) in enumerate(states):
        ai = [p[a] for p in aut]
        for b in range(a,len(states)):
            if not connected(unions[a],unions[b],join):
                continue
            if any(min(x,p[b]) < a or (min(x,p[b]) == a and max(x,p[b]) < b)
                   for x,p in zip(ai,aut)):
                continue
            total += 1
            raw = tuple(x+y+z for x,y,z in zip(K[a],K[b],port))
            corr = tuple(x+y for x,y in zip(ww[a],ww[b]))
            for N,h in profiles:
                # After the clique pivots at x=1, the 3x3 port block,
                # scaled by 2(N-2), is (N-2)*(h*raw-2I)-h*corr.
                W = tuple((N-2)*(h*x-2*(i<3))-h*y
                          for i,(x,y) in enumerate(zip(raw,corr)))
                if not negdef(W):
                    if (N,h) == (32,1):
                        break
                    continue
                chosen[N,h].append((a,b))
                if (N,h) == (32,1) and negsemi(tuple(x-2*(i<3) for i,x in enumerate(raw))):
                    # W is already definite; its increasing limit, after
                    # dividing by N-2, is semidefinite, so survives forever.
                    persistent += 1
                    f = states[b][1]
                    x,y,z = e.bit_count(),f.bit_count(),(e&f).bit_count()
                    tr,det = x+y,x*y-z*z
                    internal = sum(bit*((e>>i&1)*(e>>j&1)+(f>>i&1)*(f>>j&1))
                                   for bit,(i,j) in zip(bits,edges))
                    # 2 lim [m-L(t+1)] = U - sqrt(V), for singleton ports.
                    U = 2*(hamming[a]+hamming[b]+sum(bits)-2*internal+tr*tr-3*det)-tr
                    V = tr*tr-4*det
                    limits[U,V] += 1
    print("join",join,"connected anchored orbits",total,
          "survive all N>=32 at h=1",persistent,flush=True)
    # Exact integer-scaled isolation of the smallest limiting coefficient.
    if limits:
        d = 10**8
        upper = min(d*U-isqrt(d*d*V) for U,V in limits)
        contenders = [(k,n) for k,n in sorted(limits.items())
                      if d*k[0]-isqrt(d*d*k[1])-1 <= upper]
        print("minimum-limit contenders ((U,V),count), value (U-sqrt(V))/2:",contenders)
    for (N,h),selected in chosen.items():
        verify_batch(selected,N,h,join)
```
