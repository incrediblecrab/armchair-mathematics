```python
import itertools as it
import time
from collections import Counter
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = time.monotonic()
rng = np.random.default_rng(1300167)
U = np.uint64
I = U(sum(i << (4*i) for i in range(16)))
P = np.array([1 << (4*i) for i in range(16)], dtype=U)
T = np.array(list(it.combinations(range(16), 2)))
a, b = (4*T[:,0]).astype(U), (4*T[:,1]).astype(U)
m = np.arange(65536, dtype=np.int32) & 8191
best = np.argmin(np.stack([((m << r | m >> (13-r)) & 8191)
                           for r in range(13)]), axis=0)
sb = np.array([int(bool(b & 15))+2*int(bool(b >> 4)) for b in range(256)],
              dtype=np.uint16)
wt = np.array([x.bit_count() for x in range(65536)], dtype=np.uint8)
lut = np.empty((13,8,256),dtype=U)
for r in range(13):
    g = [(i+r)%13 if i<13 else i for i in range(16)]
    for j in range(8):
        lut[r,j] = [(g[v & 15] << (4*g[2*j])) | (g[v >> 4] << (4*g[2*j+1]))
                    for v in range(256)]

def mask(x):
    v = np.ascontiguousarray(x,dtype=U).view(np.uint8).reshape(-1,8)
    s = np.zeros(len(v),np.uint16)
    for j in range(8):
        s |= sb[v[:,j]] << (2*j)
    return s

def canon(x):
    shape = x.shape
    r = best[mask(x^I)]
    v = np.ascontiguousarray(x,dtype=U).view(np.uint8).reshape(-1,8)
    z = np.zeros(len(v),dtype=U)
    for j in range(8):
        z |= lut[r,j,v[:,j]]
    return z.reshape(shape)

def rawstar(x):
    x = np.asarray(x,dtype=U).reshape(-1,1)
    q = ((x>>a)^(x>>b)) & U(15)
    return x ^ (q<<a) ^ (q<<b)

def stars(x):
    return canon(rawstar(x))

def ell(x):
    x = int(x)
    seen = 0
    d = 16
    for i in range(16):
        if not (seen>>i & 1):
            d -= 1
            while not (seen>>i & 1):
                seen |= 1<<i
                i = (x>>(4*i))&15
    return d

def shell(d,low):
    pieces = []
    for k in range(d+1,min(2*d,low+3)+1):
        ps = []
        for p in it.permutations(range(k)):
            if any(j==i for i,j in enumerate(p)):
                continue
            seen = set()
            cycles = 0
            for i in range(k):
                if i not in seen:
                    cycles += 1
                    while i not in seen:
                        seen.add(i)
                        i = p[i]
            if k-cycles==d:
                ps.append(p)
        if not ps:
            continue
        ps = np.array(ps)
        for mask0 in np.flatnonzero((best==0)&(wt==k)&(wt[m]<=low)):
            v = np.array([j for j in range(16) if int(mask0)>>j&1])
            pieces.append(I^((v[ps]^v).astype(U)@P[v]))
    return np.sort(np.concatenate(pieces))

def member(keys,x):
    if not len(keys):
        return np.zeros(x.shape,bool)
    j = np.searchsorted(keys,x)
    return (j<len(keys)) & (keys[np.minimum(j,len(keys)-1)]==x)

R = shell(3,6)
core3 = wt[mask(R^I)&8191]
Y3 = R[core3<=3]
Y5 = shell(5,3)
assert (len(R),len(Y3),len(Y5))==(16800,2280,2640)
fixed8 = canon(np.array([int(s,16) for s in (
    "dfe0ba987654c213","01ecba98765432fd","df01ba98765432ce","dfe45a9876bc3210",
    "edf2ba987c543610","02fcba9876543d1e","ed0bca987654321f","edf13a987654b2c0")],dtype=U))
chosen = list(fixed8)
occupied = set(map(int,stars(fixed8).ravel()))
assert len(occupied)==8*120

# Seed a 5-cycle on every quartet orbit, so an all-edge quartet is
# never assumed to have equal endpoint vectors, or accepted unchecked.
four = R[wt[mask(R^I)]==4]
fm = mask(four^I)
quartets = np.unique(fm)
assert len(quartets)==140
done = set()
for q in rng.permutation(quartets):
    if int(q) in done:
        continue
    cs = np.unique(stars(four[fm==q]))
    cs = cs[wt[mask(cs^I)]==5]
    for c in rng.permutation(cs):
        z = stars([c]).ravel()
        zs = set(map(int,z))
        if len(zs)!=120 or not zs.isdisjoint(occupied):
            continue
        lower = z[member(four,z)]
        assert len(lower)==5 and ell(c)==4
        done.update(map(int,mask(lower^I)))
        occupied.update(zs)
        chosen.append(c)
        break
    assert int(q) in done
print("starting root/quartet pins",len(chosen),"quartets with singleton insertion",len(done),flush=True)

# Exact cover on a bounded band. Sample actual center choices, never
# representative row counts. Incrementally impose unit capacity on all
# 120 products, including products outside the band and the outward layer.
def solve_band(target,d,width,deadline):
    taken = np.array(sorted(occupied),dtype=U)
    target = target[~member(taken,target)]
    if not len(target):
        return True
    candidates = stars(target)
    moved = mask(target^I)
    edge = (1<<T[:,0]) | (1<<T[:,1])
    detached = ((moved[:,None] & edge)==0) & (edge<8192)
    if d==5:
        good = detached.copy()
    else:
        good = (wt[mask(candidates^I)].reshape(candidates.shape)>=5)
    options = []
    for i in range(len(target)):
        ds = np.flatnonzero(detached[i]&good[i])
        rest = np.flatnonzero(~detached[i]&good[i])
        ds = rng.permutation(ds)[:width]
        rest = rng.permutation(rest)[:width//2]
        options.append(candidates[i,np.r_[ds,rest]])
    cs = np.unique(np.concatenate(options))
    okcs, tabs = [],[]
    for k in range(0,len(cs),256):
        c = cs[k:k+256]
        z = np.sort(stars(c),axis=1)
        good = np.all(z[:,1:]!=z[:,:-1],axis=1) & ~np.any(member(taken,z),axis=1)
        okcs.append(c[good]); tabs.append(z[good])
    cs = np.concatenate(okcs)
    z = np.concatenate(tabs)
    del tabs,options,candidates
    # Compile product -> center incidence, including upper neighbors.
    flat = z.ravel()
    order = np.argsort(flat,kind="stable")
    values = flat[order]
    idx = (order//120).astype(np.int32)+1
    del order
    left,right = np.searchsorted(values,target),np.searchsorted(values,target,side="right")
    if np.any(left==right):
        print("sampled band",d,width,"zero-degree targets",int(np.sum(left==right)),flush=True)
        return False
    top = len(cs)
    with Solver(name="cadical195") as s:
        def amo(xs):
            nonlocal top
            if len(xs)<=5:
                for i,j in it.combinations(xs,2):
                    s.add_clause([-i,-j])
            else:
                enc = CardEnc.atmost(xs,bound=1,top_id=top,encoding=EncType.seqcounter)
                s.append_formula(enc.clauses)
                top = enc.nv
        for l,r in zip(left,right):
            xs = idx[l:r].tolist()
            s.add_clause(xs)
            amo(xs)
        rounds = 0
        while time.monotonic()<deadline:
            s.conf_budget(1800)
            ans = s.solve_limited()
            if ans is not True:
                print("sampled band",d,width,"SAT",ans,"lazy rounds",rounds,flush=True)
                return ans
            take = np.array([v-1 for v in s.get_model() if 0<v<=len(cs)],dtype=np.int32)
            vv = np.sort(z[take].ravel())
            clash = np.unique(vv[1:][vv[1:]==vv[:-1]])
            if not len(clash):
                assert np.all(member(vv,target))
                assert not np.any(member(taken,vv))
                chosen.extend(cs[take])
                occupied.update(map(int,vv))
                print("band certificate: layer, sampled width, primary rows, new centers, lazy rounds",
                      d,width,len(target),len(take),rounds,flush=True)
                return True
            lo,hi = np.searchsorted(values,clash),np.searchsorted(values,clash,side="right")
            for l,r in zip(lo,hi):
                amo(idx[l:r].tolist())
            rounds += 1
    return None

for d,target in ((3,Y3),(5,Y5)):
    end = start+(125 if d==3 else 242)
    for width in (9,18,32):
        if time.monotonic()>end:
            break
        if solve_band(target,d,width,end) is True:
            break
    left = [y for y in target if int(y) not in occupied]
    # If the global sampled solver ran out of budget, use all corrections
    # on each remaining target, recording misses, not inferring UNSAT.
    for y in left:
        if int(y) in occupied:
            continue
        cs = stars([y]).ravel()
        if d==5:
            edge = (1<<T[:,0]) | (1<<T[:,1])
            cs = cs[((int(mask(np.array([y])^I)[0])&edge)==0)&(edge<8192)]
        else:
            cs = cs[wt[mask(cs^I)]>=5]
        for c in rng.permutation(cs):
            zs = set(map(int,stars([c]).ravel()))
            if len(zs)==120 and zs.isdisjoint(occupied):
                chosen.append(c)
                occupied.update(zs)
                break
    print("verified local layer",d,"covered",sum(int(x) in occupied for x in target),
          "of",len(target),"time",round(time.monotonic()-start,1),flush=True)

# Test the whole family of translates around the 13 forced pins without
# storing their tens of millions of expanded products. Each base product
# must agree with the identity at >=6 core inputs, but with every other
# cyclic shift at <=5. This separates different right translates exactly.
chosen = np.sort(np.asarray(chosen,dtype=U))
z = np.concatenate([stars(chosen[k:k+256]).ravel() for k in range(0,len(chosen),256)])
assert len(np.unique(z))==len(z)==120*len(chosen)
assert np.all(wt[mask(chosen^I)&8191]<=5)
z = np.unique(np.r_[z,canon(rawstar([I])).ravel()])
mins,maxs = 13,0
for k in range(0,len(z),4096):
    v = ((z[k:k+4096,None]>>(4*np.arange(13,dtype=U)))&U(15)).astype(np.int16)
    for shift in range(13):
        agree = (v==(np.arange(13)+shift)%13).sum(axis=1)
        if not shift:
            mins = min(mins,int(agree.min()))
        else:
            maxs = max(maxs,int(agree.max()))
assert mins>=6 and maxs<=5
print("translation separation: min identity matches, max nonidentity matches",mins,maxs,flush=True)
print("actual disjoint centers and distinct odd products across 13 translates:",
      13*(1+13*len(chosen)),120*13*(1+13*len(chosen)),flush=True)

# Give the ordinary distance-from-id histogram of the certified band,
# including any outermost targets reached by translation.
base = np.r_[np.unique(canon(rawstar([I]))),Y3,Y5]
base = base[member(z,base)]
counts = Counter()
for s in range(13):
    g = np.array([(j+s)%13 if j<13 else j for j in range(16)],dtype=U)
    trans = np.zeros(len(base),dtype=U)
    for i in range(16):
        trans |= g[((base>>(4*i))&U(15)).astype(int)]<<(4*i)
    for x,y in zip(base,trans):
        multiplicity = 1 if int(mask(np.array([x])^I)[0])&8191==0 else 13
        counts[ell(y)] += multiplicity
print("covered low-core targets across translates by ordinary odd layer:",sorted(counts.items()))
print("base center-orbit lengths:",sorted(Counter(ell(c) for c in chosen).items()))
import hashlib
print("sorted little-endian uint64 base centers SHA256:",
      hashlib.sha256(chosen.astype("<u8").tobytes()).hexdigest())
```
