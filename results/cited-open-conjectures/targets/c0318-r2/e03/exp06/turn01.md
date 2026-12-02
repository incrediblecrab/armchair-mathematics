```python
from math import comb, prod
from time import monotonic
from tempfile import NamedTemporaryFile
import json

def C(k):
    return comb(2*k, k)//(k+1)

def mul_linear(poly, a, b):
    out = [0]*(len(poly)+1)
    for i, x in enumerate(poly):
        out[i] += a*x
        out[i+1] += b*x
    return out

def instance(m, extras, g, h, p, q0):
    # g and h denote the original sides (g,g+1) and (h,h+1).
    D = [tuple(sorted(((i-1)%m, (i+1)%m))) for i in range(m)] + extras
    H = m+p-2
    P = []
    for d in range(H+1):
        # C_(q+d) multiplied by prod_(i=1)^H(q+i+1)/C_q, q=q0+t.
        poly = [1]
        for i in range(1, H+1):
            poly = mul_linear(poly, 4*(q0+i)-2, 4) if i <= d else mul_linear(poly, q0+i+1, 1)
        P.append(poly)

    W = {}
    def dissect(mask, start, faces):
        fixed, growing = 1, None
        for face in faces:
            d = len(face)-2 + p*int(g in face and (g+1)%m in face)
            if h in face and (h+1)%m in face:
                assert growing is None
                growing = d
            else:
                fixed *= C(d)
        assert growing is not None
        W[mask] = [fixed*x for x in P[growing]]
        for j in range(start, len(D)):
            a,b = D[j]
            for k,face in enumerate(faces):
                if a in face and b in face:
                    u,v = sorted((face.index(a), face.index(b)))
                    left, right = face[u:v+1], face[v:]+face[:u+1]
                    assert min(len(left),len(right)) >= 3
                    dissect(mask | (1<<j), j+1, faces[:k]+faces[k+1:]+[left,right])
                    break
    dissect(0, 0, [tuple(range(m))])
    for j in range(len(D)):
        bit = 1<<j
        for s, w in W.items():
            if s & bit:
                W[s^bit] = [a-b for a,b in zip(W[s^bit], w)]
    assert list(map(sum, zip(*W.values()))) == P[H]
    assert all(w[0] >= 0 for w in W.values())
    for i in range(m):
        if i not in (g,(g+1)%m,h,(h+1)%m):
            assert list(map(sum, zip(*(w for s,w in W.items() if s>>i&1)))) == P[H-1]
    return D, W, P[H-1]

def certify(weights, target, seconds=0.85):
    # Singletons need no search: every selected trace then contains that chord.
    masks = sorted((s for s,w in weights.items() if s.bit_count() >= 2 and w > 0),
                   key=lambda s:(s.bit_count(), -weights[s], s))
    deadline = monotonic()+seconds
    calls = 0

    def go(pool, room, chosen):
        nonlocal calls
        calls += 1
        if calls % 64 == 0 and monotonic() >= deadline:
            raise TimeoutError
        if room < 0:
            return chosen
        if sum(weights[s] for s in pool) <= room:
            return None
        # A bin consists of pairwise disjoint masks; at most one can be used.
        bins, cost = [], 0
        for s in sorted(pool, key=weights.__getitem__, reverse=True):
            for i,b in enumerate(bins):
                if not s & b:
                    bins[i] |= s
                    break
            else:
                bins.append(s)
                cost += weights[s]
                if cost > room:
                    break
        if cost <= room:
            return None
        remaining = sum(weights[s] for s in pool)
        for i,s in enumerate(pool):
            if remaining <= room:
                break
            ans = go([v for v in pool[i+1:] if v&s], room-weights[s], chosen+[s])
            if ans is not None:
                return ans
            remaining -= weights[s]
        return None

    try:
        witness = go(masks, target, [])
        if witness is not None:
            assert sum(weights[s] for s in witness)>target
            assert all(a&b for i,a in enumerate(witness) for b in witness[:i])
        return ("pass" if witness is None else "excess"), calls, witness
    except TimeoutError:
        return "timeout", calls, None

data = []
for m,extra,g,h,prange in [
    (9, [(0,4),(0,5),(1,4),(1,5)], 0,4,range(1,7)),
    (10,[(0,5),(2,7)], 2,7,range(1,5)),
]:
    for p in prange:
        q0 = max(1,13-m-p)
        D,W,target = instance(m,extra,g,h,p,q0)
        failed, calls = [], 0
        for j,tj in enumerate(target):
            status,k,witness = certify({s:v[j] for s,v in W.items()}, tj)
            calls += k
            if status != "pass":
                failed.append([j,status,witness])
        data.append(dict(m=m,p=p,q0=q0,D=D,W=W,target=target,failed=failed))
        print("m,p,q0", (m,p,q0), "positive nonempty traces at q0",
              sum(s!=0 and w[0]>0 for s,w in W.items()),
              "star", C(m+p+q0-3), "coefficient bounds", len(target)-len(failed),
              "/", len(target), "unresolved", [(j,s) for j,s,_ in failed],
              "search nodes", calls, flush=True)

with NamedTemporaryFile(mode="w", prefix="kalai-tail-", suffix=".json", delete=False) as f:
    json.dump(data,f)
    print("Exact coefficient tables:",f.name)
```
