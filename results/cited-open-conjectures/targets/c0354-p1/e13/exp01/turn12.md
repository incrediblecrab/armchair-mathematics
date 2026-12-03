```python
from functools import cache
from math import comb
from pathlib import Path
import tempfile, gzip, json
import numpy as np

# The B+1 slice-count witness from turn 11 keeps C[3,3]=162.
# Test whether it can be realized even if ALL the other traces are rearranged.
# Also compute exact deep-layer caps conditional on an actual product outsider.
D, B = 17, 1260872
out = Path(tempfile.mkdtemp(prefix="slice-layer-rigidity17-"))

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def members(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length()-1
        bits ^= low

@cache
def pref(S,d):
    return tuple((S & ((1<<j)-1)).bit_count() for j in range(d+1))

def passes(T,V,d):
    a,S,b = T
    c,R,f = V
    pk = max(x+y-j for j,(x,y) in enumerate(zip(pref(S,d),pref(R,d))))
    return pk >= max(a+c,S.bit_count()+R.bit_count()+b+f-d)

def rc(T):
    a,S,b = T
    return b,((1<<D)-1)^int(f"{S:017b}"[::-1],2),a

def dominates(T,V):
    a,S,b = T
    c,R,f = V
    diff = min(x-y for x,y in zip(pref(S,D),pref(R,D)))
    return diff >= max(a-c,S.bit_count()+b-R.bit_count()-f)

# If a set escapes the left condition of P4, retain its a and trace rank,
# discard b, and move its ones left subject to still failing that condition.
raw = set()
for a in range(5):
    for k in range(D+1):
        h = min(k,a+3)
        if k-h > 9:
            continue
        S = ((1<<h)-1) | (((1<<(k-h))-1)<<8)
        T = a,S,0
        if passes(T,T,D):
            raw.add(T)
left = [T for T in sorted(raw) if not any(
    V!=T and dominates(V,T) and (not dominates(T,V) or V<T) for V in raw)]
assert all(any(dominates(T,V) for T in left) for V in raw)
seeds = sorted(set(left) | {rc(T) for T in left})
print("Actual dominating escape seeds:",len(left),"left,",len(seeds),"both sides")

mask = np.arange(1<<D,dtype=np.int32)
pre = np.array([np.zeros(len(mask),dtype=np.int16) for _ in range(D+1)])
for j in range(1,D+1):
    pre[j] = pre[j-1]+((mask>>(j-1))&1)
rank = pre[-1]
peak = np.max(2*pre-np.arange(D+1)[:,None],axis=0)

@cache
def against(T):
    return np.maximum.reduce([pre[j]+x-j for j,x in enumerate(pref(T[1],D))])

def allowed(a,b,T):
    c,R,f = T
    v = against(T)
    return (v>=a+c)&(v>=rank+R.bit_count()+b+f-D)

def prodmask(a,b):
    return (pre[8]>=4+a)&(rank-pre[9]<=4-b)

def maximal_cliques(adj):
    ans = []
    def visit(R,P,X):
        if not P:
            if not X:
                ans.append(tuple(members(R)))
            return
        pivot = max(members(P|X),key=lambda j:(P&adj[j]).bit_count())
        for i in members(P & ~adj[pivot]):
            bit = 1<<i
            visit(R|bit,P&adj[i],X&adj[i])
            P ^= bit
            X |= bit
    visit(0,(1<<len(adj))-1,0)
    return ans

records = {}
for a in range(5):
    for b in range(5):
        if not 6 <= a+b < 8:
            continue
        # The layer is a prefix-passing (2a,2b)-family on the 17 middle
        # positions. Its new middle has only 3 or 5 coordinates.
        p,q = 2*a,2*b
        d = D-p-q
        good = (peak>=p)&(peak>=2*rank+q-D)
        ids = np.flatnonzero(good)
        code = (((p-pre[p,ids]).astype(np.int32) << d) |
                ((ids>>p)&((1<<d)-1))*(q+1) if False else None)
        code = (((p-pre[p,ids]).astype(np.int32)*(1<<d)
                 +((ids>>p)&((1<<d)-1)))*(q+1)
                +(rank[ids]-pre[D-q,ids]))
        keys, inv, weight = np.unique(code,return_inverse=True,return_counts=True)
        ts = [(int(k)//(q+1)>>d,(int(k)//(q+1))&((1<<d)-1),int(k)%(q+1))
              for k in keys]
        assert all(passes(t,t,d) for t in ts)
        assert [C(p,i)*C(q,j) for i,S,j in ts] == weight.tolist()
        adj = [sum(1<<j for j,v in enumerate(ts) if i!=j and passes(t,v,d))
               for i,t in enumerate(ts)]
        cliques = maximal_cliques(adj)
        mat = np.zeros((len(cliques),len(ts)),dtype=np.int64)
        for i,g in enumerate(cliques):
            mat[i,list(g)] = 1
        val = mat@weight
        H = int(val.max())
        opts = np.flatnonzero(val==H)
        canonical = prodmask(a,b)
        canoncount = int(canonical.sum())
        unique_product = len(opts)==1 and np.array_equal(
            canonical[ids],mat[opts[0],inv].astype(bool))
        caps = []
        attaining = []
        for seed in seeds:
            ok = allowed(a,b,seed)[ids]
            ct = np.bincount(inv[ok],minlength=len(ts)).astype(np.int64)
            score = mat@ct
            ix = int(score.argmax())
            caps.append(int(score[ix]))
            attaining.append(ix)
        print("layer",(a,b),"inner types",len(ts),"maximal cliques",len(cliques),
              "unrestricted max",H,"maximizers",len(opts),
              "P4 count",canoncount,"unique P4",unique_product,
              "max with an actual outsider",max(caps),flush=True)
        records[a,b] = dict(types=ts,cliques=cliques,cap=caps,attaining=attaining,
                            maximum=H,unique_P4=bool(unique_product))

R = (3,0xfe,3)  # trace {2,...,8}; its reverse-complement forces the other side
V = rc(R)
assert prodmask(3,3)[R[1]] and prodmask(3,3)[V[1]]
for a in range(5):
    for b in range(5):
        good = (peak>=2*a)&(peak>=2*rank+2*b-D)
        assert np.array_equal(good & allowed(a,b,R) & allowed(a,b,V),prodmask(a,b))
print("Explicit pair of layer-(3,3) traces whose common neighborhood is P4:",R,V)

rec = records[3,3]
print("Sparse count certificate: proposed C[3,3]=162, C[4,0]=329;",
      "max C[3,3] if any product outsider is selected:",max(rec["cap"]),
      "P4 has only",int(prodmask(4,0).sum()),"traces in (4,0)")
if rec["unique_P4"] and rec["maximum"]==162:
    assert max(rec["cap"])<162
    print("B+1 count vector is impossible even after arbitrary rearrangement of ALL layers.")
    print("Exact zero-top maximum conditional on C[3,3]=162:",B-2)

with gzip.open(out/"deep-layer-certificates.json.gz","wt") as f:
    json.dump({"seeds":seeds,"records":{str(k):v for k,v in records.items()}},f,
              separators=(",",":"))
print("Archive",str(out))
```
