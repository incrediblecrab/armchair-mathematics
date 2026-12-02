```python
from collections import Counter, deque
from functools import cache
from hashlib import sha256
from time import monotonic

start = monotonic()
K = 16796
ch = [(i,j) for i in range(13) for j in range(i+2,13) if (i,j)!=(0,12)]
bit = {e:1<<k for k,e in enumerate(ch)}
ear = [bit[tuple(sorted(((i-1)%13,(i+1)%13)))] for i in range(13)]
E = sum(ear)

@cache
def base(i,j):
    if j-i<=2: return ((),)
    return tuple(l+r+(((i,k),) if k-i>1 else ())+(((k,j),) if j-k>1 else ())
                 for k in range(i+1,j) for l in base(i,k) for r in base(k,j))

piv = {}
for U in base(0,11):
    D = sorted([1,11]+[j for i,j in U if i==0])
    q = sum(bit[i+1,j+1] for i,j in U if i)
    d = sum(1<<j for j in D)
    for x in D:
        t = q | sum(bit[1,j+1] for j in D if 1<j<=x) | sum(bit[0,j+1] for j in D if x<=j<11)
        assert t not in piv
        piv[t] = q,d,x
P = sorted(piv)
assert len(P)==58786 and all(t.bit_count()==10 for t in P)
assert all(sum(bool(t&b) for t in P)==K for b in ear)
def meet(t,u):
    q,d,x = piv[t]
    p,e,y = piv[u]
    v = d&e&~2
    return bool(q&p or min(x,y)>=(v&-v).bit_length()-1
                or max(x,y)<=(d&e&~(1<<11)).bit_length()-1)

def image(t,s,k):
    return sum(bit[tuple(sorted(((s*i+k)%13,(s*j+k)%13)))]
               for i,j in ch if bit[i,j]&t)
two = {t for t in P if (t&E).bit_count()==2}
assert all((t&E).bit_count()>=2 for t in P)
anchors = {}
covered = set()
for d in range(2,7):
    spec = ear[0]|ear[d]
    anchors[d] = sorted(t for t in two if t&E==spec and t<=image(t,-1,d))
    for t in anchors[d]:
        orb = {image(t,s,k) for s in (-1,1) for k in range(13)}
        assert not covered.intersection(orb)
        covered.update(orb)
assert covered==two
print("two-ear coverage:",len(covered),"distinct pivots, dihedral representatives",
      [len(anchors[d]) for d in range(2,7)],flush=True)

def options(rows,bins):
    tab = [bytearray((len(bins)+7)//8) for _ in ch]
    for j,u in enumerate(bins):
        while u:
            b = u&-u
            tab[b.bit_length()-1][j//8] |= 1<<(j%8)
            u ^= b
    tab = [int.from_bytes(a,'little') for a in tab]
    full = (1<<len(bins))-1
    out = {}
    for u in rows:
        t,bad = u,0
        while t:
            b = t&-t
            bad |= tab[b.bit_length()-1]
            t ^= b
        out[u] = full^bad
    return out

# Augment immediately upon discovering an owner with a free destination.
# Otherwise continue breadth-first, exhausting a bin at most once.
def matching(rows,opt,m):
    owner = [None]*m
    free = (1<<m)-1
    for root in rows:
        end = opt[root]&free
        if end:
            b = end&-end
            free ^= b
            owner[b.bit_length()-1] = root
            continue
        queue = deque([root])
        parent = {}
        scanned = 0
        while queue and not end:
            u = queue.popleft()
            v = opt[u]&~scanned
            scanned |= v
            while v:
                b = v&-v
                j = b.bit_length()-1
                w = owner[j]
                assert w is not None
                parent[w] = (u,j)
                end = opt[w]&free
                if end: break
                queue.append(w)
                v ^= b
        if not end: return None
        b = end&-end
        free ^= b
        j = b.bit_length()-1
        while w!=root:
            owner[j] = w
            w,j = parent[w]
        owner[j] = root
    return owner

# The untested suffix of distance six goes first. A branch digest
# identifies its explicit partition, in increasing initial-bin order.
results = {}
for d in (6,2,3,4,5):
    if monotonic()-start>258: break
    a,b = ear[0],ear[d]
    both = [u for u in P if u&a and u&b]
    left = [u for u in P if u&a and not u&b]
    right = [u for u in P if u&b and not u&a]
    zero = [u for u in P if not u&(a|b)]
    opt = options(right,left)
    ordered = sorted(right,key=lambda u:(opt[u].bit_count(),u))
    pair = matching(ordered,opt,len(left))
    assert pair is not None and set(pair)==set(right)
    assert all(not(x&y) and not meet(x,y) for x,y in zip(left,pair))
    fixed = [(u,) for u in both]+list(zip(left,pair))
    assert len(fixed)==K and sorted(u for p in fixed for u in p)==sorted(both+left+right)
    masks = [sum(p) for p in fixed]
    del opt
    opt = options(zero,masks)
    ordered = sorted(zero,key=lambda u:(opt[u].bit_count(),u))
    ids = list(range(len(anchors[d])))
    if d==6: ids=ids[32:]+ids[:32]
    done, fail = [],[]
    for i in ids:
        if monotonic()-start>260: break
        t = anchors[d][i]
        rows = [u for u in ordered if u&t]
        extra = matching(rows,opt,K)
        if extra is None:
            fail.append(i)
            continue
        assert {u for u in extra if u is not None}==set(rows)
        assert sum(u is not None for u in extra)==len(rows)
        assert all(not(u&v) and not meet(u,v) for p,u in zip(fixed,extra)
                   if u is not None for v in p)
        assert len(rows)+len(both)+len(left)+len(right)==sum(bool(t&u) for u in P)
        h = sha256(t.to_bytes(9,'little'))
        for p,u in zip(fixed,extra):
            h.update(bytes([len(p)+(u is not None)]))
            for v in p: h.update(v.to_bytes(9,'little'))
            if u is not None: h.update(u.to_bytes(9,'little'))
        results[d,i]=h.digest()
        done.append(i)
        if d==6 and i==65:
            print("previously missing distance-six suffix:",len(done),"/ 34; failures",fail,
                  "digest",sha256(b''.join(results[d,j] for j in done)).hexdigest(),
                  "seconds",round(monotonic()-start,1),flush=True)
    print("distance",d,"certified",len(done),"of",len(ids),"failures",fail,
          "digest",sha256(b''.join(results[d,j] for j in sorted(done))).hexdigest(),
          "seconds",round(monotonic()-start,1),flush=True)
    del opt
print("certified this run",len(results),"of 136; uncertified after union with turn 1:",
      [(d,i) for d in range(2,7) for i in range(len(anchors[d]))
       if (d,i) not in results and d==6 and i>=32],flush=True)
```
