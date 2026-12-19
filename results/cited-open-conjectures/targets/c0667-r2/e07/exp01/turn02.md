```python
import numpy as np
from math import comb

# Project each vertex onto the span from the first to the last junction.
# The resulting weighted path has a unique median vertex or an equal-split edge.
# A nonempty side of that cut is a rooted limb containing a terminal junction.
N = 26
ch = [()]  # ID 0 = empty, not a vertex
def node(*kids):
    ch.append(kids)
    return len(ch)-1

P = [0]
for m in range(1, N+1):
    P.append(node(P[-1]) if m > 1 else node())

L = [[] for _ in range(N//2+1)]
for m in range(3, len(L)):
    L[m].extend(node(v) for v in L[m-1])
    L[m].extend(node(P[a], P[m-1-a]) for a in range(1, (m-1)//2+1))
    for a in range(1, m-3):
        L[m].extend(node(P[a], v) for v in L[m-1-a])

# Exact dyadic enclosures of diagonal resolvent entries and their reciprocals.
# At nonintegral rationals every nonempty forest determinant is nonzero.
D, S = 512, 1 << 32
js = range(480, 643)
probes = sorted(range(480, 641), key=lambda j: (-(j & -j).bit_length(), abs(j-554)))
tab = {}
for j in js:
    p = 2*j+1
    det, minor, count = [1], [0], [0]
    resp, inv, childcount = [0], [0], [0]
    for kids in ch[1:]:
        d, h, c = p, 1, 0
        for v in kids:
            d, h = d*det[v]-D*D*h*minor[v], h*det[v]
            c += count[v]
        assert d and h
        det.append(d)
        minor.append(h)
        count.append(c + ((d < 0) != (h < 0)))
        childcount.append(c)
        resp.append((S*D*h)//d)
        inv.append((S*d)//(D*h))
    assert max(map(abs, resp+inv)) < 1 << 59
    tab[j] = (p*S//D, np.array(resp, np.int64), np.array(inv, np.int64),
              np.array(count, np.int8), np.array(childcount, np.int8))

def one(j, u, v, w):
    x, r, t, c, cc = tab[j]
    if w < 0:  # join roots by an edge; last pivot is 1/r_v - r_u
        base = c[u] + cc[v]
        m = t[v] - r[u]
        return ((base == 1) & (m >= 1)) | ((base == 0) & (m <= -1))
    base = c[u] + c[v] + c[w]
    m = x - r[u] - r[v] - r[w]
    # The exact scaled center pivot lies in (m-3,m].
    return ((base == 1) & (m >= 3)) | ((base == 0) & (m < 0))

def parent_list(u, v, w):
    par = []
    def put(z, parent):
        if z:
            i = len(par)
            par.append(parent)
            for k in ch[z]:
                put(k, i)
    if w < 0:
        put(u, -1)
        put(v, 0)
    else:
        par.append(-1)
        for z in (u,v,w):
            put(z, 0)
    return par

def describe(par):
    adj = [[] for _ in par]
    for i in range(1,len(par)):
        adj[i].append(par[i])
        adj[par[i]].append(i)
    hubs = [i for i,a in enumerate(adj) if len(a)==3]
    if not hubs:
        return ("path",len(par)), False, False
    arms, links = {}, {}
    for h in hubs:
        arms[h], links[h] = [], []
        for v in adj[h]:
            d, prev = 1, h
            while len(adj[v])==2:
                prev,v = v, next(t for t in adj[v] if t!=prev)
                d += 1
            if len(adj[v])==1:
                arms[h].append(d)
            else:
                links[h].append((v,d))
    if len(hubs)==1:
        a = tuple(sorted(arms[hubs[0]]))
        return ("Y",)+a, len(set(a))==3, len(set(a))==3
    h = next(t for t in hubs if len(links[t])==1)
    word = sorted(arms[h])
    prev = -1
    while True:
        nxt = [(v,d) for v,d in links[h] if v!=prev]
        if not nxt:
            break
        (v,d), = nxt
        word.append(d)
        prev,h = h,v
        word.extend(sorted(arms[h], reverse=True))
    word = tuple(word)
    assert sum(word)==len(par)-1 and len(word)==2*len(hubs)+1
    asym = word != word[::-1]
    rigid = asym and word[0]!=word[1] and word[-1]!=word[-2]
    return ("word",)+min(word,word[::-1]), asym, rigid

def above(par, p, d2):
    a, b = [p]*len(par), [1]*len(par)
    c = 0
    for i in range(len(par)-1,-1,-1):
        v, h = a[i], b[i]
        c += (v<0) != (h<0)
        if i:
            k = par[i]
            a[k], b[k] = a[k]*v-d2*b[k]*h, b[k]*v
    return c

def cert(par, d):
    roots = []
    for rank in (1,2):
        l,h = -1, 2*d
        while h-l>1:
            m = (l+h)//2
            if above(par,2*m+1,d*d)>=rank:
                l=m
            else:
                h=m
        roots.append((2*l+1,2*h+1))
    (a,b),(c,e) = roots
    return (a-e,b-c), roots

def expected(n):
    s, H = n-1, (n-2)//2
    total = 1 + sum(1 for a in range(1,n) for b in range(a,n) if s-a-b>=b)
    for k in range(2,H+1):
        q = 2*k-3
        oriented = sum((a//2)*(b//2)*comb(s-a-b-1,q-1)
                       for a in range(2,s) for b in range(2,s-a-q+1))
        pal = sum((a//2)*comb(H-a,k-2) for a in range(2,H+1) if H-a>=k-2)
        assert not (oriented+pal)%2
        total += (oriented+pal)//2
    return total

def run(n):
    H = (n-1)//2
    small, F = 1<<18, 1<<48
    total = 0
    pending = []
    def group(A,B,w,unordered=False):
        nonlocal total
        A,B = np.asarray(A,np.int32),np.asarray(B,np.int32)
        if unordered:
            i,j = np.triu_indices(len(A))
            u,v = A[i],B[j]
        else:
            u,v = np.repeat(A,len(B)),np.tile(B,len(A))
        total += len(u)
        for j in probes:
            if len(u)<=8:
                break
            ok = one(j,u,v,w) & one(j+2,u,v,w)
            if ok.any():
                keep = ~ok
                u,v = u[keep],v[keep]
        pending.extend((int(a),int(b),w) for a,b in zip(u,v))

    group([P[n-1]],[0],0)
    for a in range(1,n):
        for b in range(a,n):
            c=n-1-a-b
            if c<b:
                break
            group([P[a]],[P[b]],P[c])
    for i in range(3,H+1):
        # Weighted median at a terminal junction.
        for a in range(1,(n-1-i)//2+1):
            group(L[i],[P[a]],P[n-1-i-a])
        # Weighted median internal to the junction span.
        for j in range(i,H+1):
            group(L[i],L[j],P[n-1-i-j],i==j)
    if n%2==0:
        group(L[n//2],L[n//2],-1,True)
    assert total==expected(n), (total,expected(n))
    print("order",n,"classes",total,"certified g>1/128 at two probes",total-len(pending),
          "to refine",len(pending),flush=True)
    records = []
    for rep in pending:
        par = parent_list(*rep)
        assert len(par)==n
        gap,_ = cert(par,small)
        label,asym,rigid = describe(par)
        records.append((gap,rep,label,asym,rigid))
    print("refined below 1/128 certainly/possibly",
          sum(r[0][1]<=small//128 for r in records),
          sum(r[0][0]<small//128 for r in records),flush=True)
    for kind,idx in (("all",None),("no span reversal",3),("trivial automorphisms",4)):
        rows = [r for r in records if idx is None or r[idx]]
        if not rows:
            print(kind,"all screened")
            continue
        ub = min(r[0][1] for r in rows)
        contenders = [r for r in rows if r[0][0]<=ub]
        fine = sorted((cert(parent_list(*r[1]),F),r[2],r[1]) for r in contenders)
        (gap,roots),label,rep = fine[0]
        other = min([F//128] + [r[0][0]*(F//small) for r in rows if r[0][0]>ub]
                    + [z[0][0][0] for z in fine[1:]])
        print(kind,label,"F-gap",gap,"F-roots",roots,"every other F-gap >",other,
              "sector minimum certified",gap[1]<=other,flush=True)

for n in (25,26):
    run(n)
```
