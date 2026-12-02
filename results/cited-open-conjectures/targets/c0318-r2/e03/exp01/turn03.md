```python
from functools import cache
from collections import deque
from random import Random
from time import monotonic
from hashlib import sha256

start = monotonic()
rng = Random(20261202)
n = 13
ch = [(a,b) for a in range(n) for b in range(a+2,n) if (a,b)!=(0,12)]
bit = {e:1<<j for j,e in enumerate(ch)}
def bits(x):
    while x:
        z = x & -x
        yield z
        x ^= z
def ix(x):
    return x.bit_length()-1
@cache
def tri(a,b):
    if b-a<=2:
        return (0,)
    return tuple(x|y|bit.get((a,k),0)|bit.get((k,b),0)
                 for k in range(a+1,b) for x in tri(a,k) for y in tri(k,b))
T = sorted(tri(0,12))
ea,eb = bit[0,2],bit[1,3]
rot = {b:bit[tuple(sorted(((a+1)%n,(c+1)%n)))] for (a,c),b in bit.items()}
A = [t for t in T if t&ea]
rng.shuffle(A)
B = [sum(rot[z] for z in bits(t)) for t in A]
O = [t for t in T if not t&(ea|eb)]
m = len(A)
U = (1<<m)-1
unit = [1<<j for j in range(m)]
assert m==16796 and len(O)==25194 and set(B)=={t for t in T if t&eb}
def cols(V):
    c = dict.fromkeys(bit.values(),0)
    for j,t in enumerate(V):
        for z in bits(t):
            c[z] |= unit[j]
    return c
def disj(t,c):
    x = 0
    for z in bits(t):
        x |= c[z]
    return U^x
ca,cb = cols(A),cols(B)
oa = [disj(t,ca) for t in O]
ob = [disj(t,cb) for t in O]
ab = [disj(t,cb) for t in A]
ba = [disj(t,ca) for t in B]
hard = [(min(a.bit_count(),b.bit_count()),(a&b).bit_count()) for a,b in zip(oa,ob)]
def pick(s):
    k = rng.randrange(m)
    y = s >> k
    return k+ix(y&-y) if y else ix(s&-s)

# Diagnose whether a triple with this outsider exists at all, independent
# of any earlier assignments. Only zero-rotation-slot outsiders need testing.
no3 = []
restricted = {}
for i,(a,b) in enumerate(zip(oa,ob)):
    if a&b:
        continue
    aa = sum(z for z in bits(a) if ab[ix(z)]&b)
    bb = sum(z for z in bits(b) if ba[ix(z)]&a)
    assert bool(aa)==bool(bb)
    if not aa:
        no3.append(i)
    restricted[i] = (aa,bb)
print("zero-slot outsiders, lacking any disjoint A-B triple:",len(restricted),len(no3),flush=True)

# Rows 0,...,|P|-1 are labeled by a fixed outsider; other rows are empty.
# Place each side by augmenting paths, allowing previously placed triples
# to change one endpoint without destroying pairwise chord-disjointness.
def partition(pool,mode=0):
    pool = sorted(pool,key=lambda i: (
        (min(x.bit_count() for x in restricted[i]) if i in restricted else hard[i][0])
        if mode==0 else (0 if i in restricted else hard[i][1]),
        hard[i],i))
    q = len(pool)
    if q>m or any(i in no3 for i in pool):
        return False,("impossible triple packing",q,sum(i in no3 for i in pool))
    d = [[oa[i] for i in pool]+[U]*(m-q),[ob[i] for i in pool]+[U]*(m-q)]
    cross = [ba,ab]
    free = [U,U]
    taken = [[-1]*m,[-1]*m]
    seated = [[-1]*m,[-1]*m]
    def row(s,j):
        other = seated[1-s][j]
        return d[s][j] if other<0 else d[s][j]&cross[s][other]
    def augment(s,j,choices):
        seen = U
        todo = deque([j])
        pred = {}
        while todo:
            u = todo.popleft()
            new = (choices if u==j else row(s,u)) & seen
            last = new & free[s]
            if last:
                v = pick(last)
                free[s] ^= unit[v]
                while True:
                    old = seated[s][u]
                    seated[s][u],taken[s][v] = v,u
                    if old<0:
                        return True
                    v,u = old,pred[old]
            seen ^= new
            for z in bits(new):
                v = ix(z)
                pred[v] = u
                todo.append(taken[s][v])
        return False
    def drop(s,j):
        v = seated[s][j]
        seated[s][j] = taken[s][v] = -1
        free[s] |= unit[v]
    for j,i in enumerate(pool):
        da,db = restricted.get(i,(d[0][j],d[1][j]))
        same = da&db&free[0]&free[1]
        if same:
            u = pick(same)
            for s in (0,1):
                seated[s][j],taken[s][u] = u,j
                free[s] ^= unit[u]
            continue
        s = int((da&free[0]).bit_count()>(db&free[1]).bit_count())
        choices, other = (db,da) if s else (da,db)
        # Prefer an unused pair, but do not truncate the feasibility test.
        avail = choices&free[s]
        opp = other&free[1-s]
        ok = False
        for z in bits(avail):
            v = ix(z)
            partners = cross[1-s][v]&opp
            if partners:
                w = pick(partners)
                for side,val in ((s,v),(1-s,w)):
                    seated[side][j],taken[side][val] = val,j
                    free[side] ^= unit[val]
                ok = True
                break
        if ok:
            continue
        for side in (s,1-s):
            cand,opp = (db,da) if side else (da,db)
            for trial in range(24):
                if not cand:
                    break
                v = pick(cand)
                cand ^= unit[v]
                partners = cross[1-side][v]&opp
                if partners and augment(side,j,unit[v]):
                    if augment(1-side,j,partners):
                        ok = True
                        break
                    drop(side,j)
            if ok:
                break
        if not ok:
            return False,("insertion",j,i)
    # Seed remaining rows on the first side; then find a maximum matching to
    # the second side, using also every earlier row in augmenting paths.
    for j,z in enumerate(bits(free[0]),q):
        v = ix(z)
        seated[0][j],taken[0][v] = v,j
    free[0] = 0
    loose = []
    for j in range(q,m):
        opts = row(1,j)&free[1]
        if opts:
            a = seated[0][j]
            b = a if opts&unit[a] else pick(opts)
            seated[1][j],taken[1][b] = b,j
            free[1] ^= unit[b]
        else:
            loose.append(j)
    for j in loose:
        if not augment(1,j,row(1,j)):
            # Swap the first-side occupant with another row, keeping every
            # second-side assignment that is already seated.
            fixed = False
            a = seated[0][j]
            for z in bits(U):
                aj = ix(z)
                k = taken[0][aj]
                if k==j or not (row(0,k)&unit[a]) or not (d[0][j]&z):
                    continue
                direct = ab[aj]&d[1][j]&free[1]
                if not direct:
                    continue
                seated[0][j],seated[0][k] = aj,a
                taken[0][aj],taken[0][a] = j,k
                assert augment(1,j,direct)
                fixed = True
                break
            if not fixed:
                return False,("final matching",free[1].bit_count())
    assert all(not f for f in free)
    assert all(set(v)==set(range(m)) for v in seated)
    h = sha256()
    for j,(a,b) in enumerate(zip(*seated)):
        i = pool[j] if j<q else -1
        assert not A[a]&B[b] and (i<0 or not O[i]&(A[a]|B[b]))
        for val in (i+1,a,b):
            h.update(val.to_bytes(2,"little"))
    return True,h.hexdigest()[:20]

base = ((2,4),(3,5),(5,8),(8,10),(10,12))
def panel(p,k):
    z = sum(bit[e] for e in p)
    return frozenset(i for i,t in enumerate(O) if (t&z).bit_count()>=k)
def apex(k):
    z = bit[1,k]|bit[2,k]
    return frozenset(i for i,t in enumerate(O) if t&z==z)
ap = {k:apex(k) for k in (4,5,11,12)}
cert = []
def attempt(label,p):
    cover = next((name for name,pp in cert if p<=pp),None)
    if cover:
        print(label,len(p),"covered by",cover,flush=True)
        return
    for mode in (0,1):
        ok,msg = partition(p,mode)
        if ok:
            cert.append((label,p))
            break
        if msg[0]=="impossible triple packing":
            break
    print(label,len(p),"verified" if ok else "unresolved",mode,msg,
          "elapsed",round(monotonic()-start,1),flush=True)

attempt("base >=2",panel(base,2))
for j in range(5):
    attempt(">=2 omit "+str(base[j]),panel(base[:j]+base[j+1:],2))
attempt("base majority",panel(base,3))
attempt("apex 4,5,11,12",frozenset.union(*ap.values()))
for k in ap:
    attempt("apex "+str(k),ap[k])
for e in ch:
    if monotonic()-start>210:
        break
    if bit[e] not in (ea,eb):
        attempt("common "+str(e),panel((e,),1))
```
