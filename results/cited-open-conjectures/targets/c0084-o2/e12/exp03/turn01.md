```python
from collections import Counter
from functools import lru_cache
from time import monotonic

start = monotonic()
E = (1, 1, 1)
letters = tuple(bytes([i]) for i in range(3))

def word(s):
    return bytes(ord(c) - 97 for c in s)

def show(r):
    return ''.join(chr(97 + i) for i in r)

v = word("abcbcbacbacbcbacbcbacbacbcbacb")
w = v[:1] + v[2:]
x = word("bcbabcbacbcbabcba")
z = word("acbacbabcbacbacbabcbacb")
assert show(w) == "acbcbacbacbcbacbcbacbacbcbacb"
assert tuple(map(len, (x,z,w,v))) == (17,23,29,30)

def engine(open_ac):
    ac, ca = (3, 2) if open_ac else (0, 0)
    # Right orbit of a strictly dominant functional in the simple-root basis.
    def step(p, s):
        i,j,k = p
        if s == 0: return (-i, j+i, k+ac*i)
        if s == 1: return (i+2*j, -j, k+3*j)
        return (i+ca*k, j+k, -k)

    @lru_cache(maxsize=32768)
    def val(r):
        return step(val(r[:-1]), r[-1]) if r else E

    def le(p, r):
        for s in reversed(r):
            if p[s] < 0:
                p = step(p, s)
        return p == E

    def section(p, r):
        # At prefix i retain exactly [floor[i], prefix[i]].
        floors = [p]
        for s in reversed(r):
            if p[s] < 0:
                p = step(p, s)
            floors.append(p)
        if p != E: return {}
        floors.reverse()
        D = {E:b''}
        for i,s in enumerate(r, 1):
            lo = floors[i]
            descended = lo[s] < 0
            nxt = {}
            for h,b in D.items():
                if h[s] > 0:
                    nxt[step(h,s)] = b + letters[s]
                    if not descended or le(lo,b):
                        nxt[h] = b
            D = nxt
        return D

    @lru_cache(maxsize=8192)
    def deletions(r):
        if not r: return ()
        b,s = r[:-1],r[-1]
        return (val(b),) + tuple(step(p,s) for p in deletions(b))

    def measure(X, W, V):
        D = section(X,V)
        assert X in D
        old = {h for h in D if le(h,W)}
        Q = {h:len(b)-len(V) for h,b in D.items()}
        P = {h:len(D[h])-len(W) for h in old}
        n = dict.fromkeys(old,0)
        star = []
        for y,b in D.items():
            if y == X: continue
            inside = y in old
            for h in deletions(b):
                if h not in D: continue
                Q[h] += 1
                if inside:
                    P[h] += 1
                elif h in old:
                    n[h] += 1
                if h == X:
                    star.append(y)
        assert len(set(star)) == len(star) == Q[X] + len(V) - len(D[X])
        assert min(Q.values()) >= 0 and all(k >= 0 for k in P.values())
        assert all(Q[h] == P[h] + n[h] - 1 for h in old)
        return D,P,Q,star
    return val,le,measure

down,down_le,down_measure = engine(False)
up,le,measure = engine(True)
D0,P0,Q0,S0 = down_measure(down(x),w,v)
control = (P0[down(x)], Q0[down(x)], P0[down(z)], Q0[down(z)],
           sum(P0.get(h,0)>0 for h in S0), sum(Q0[h]>0 for h in S0))
print("downstairs control (source W,V; marked W,V; detectors W,V):",control,flush=True)
assert control == (0,0,2,1,4,2)

braids = []
for i,j,m in [(0,1,4),(1,2,6),(0,2,2)]:
    b = bytes([i,j])*(m//2)
    braids.extend([(b,b[::-1]),(b[::-1],b)])

def lifts(seed):
    assert all(down(seed[:i])[s] > 0 for i,s in enumerate(seed))
    seen = {seed}
    stack = [seed]
    while stack:
        b = stack.pop()
        for a,c in braids:
            j = b.find(a)
            while j >= 0:
                t = b[:j]+c+b[j+len(a):]
                if t not in seen:
                    seen.add(t)
                    stack.append(t)
                j = b.find(a,j+1)
    reps = {}
    for b in sorted(seen):
        reps.setdefault(up(b),b)
    return len(seen),reps

counts = []
reps = []
for b in (v,w,x,z):
    k,r = lifts(b)
    counts.append((k,len(r)))
    reps.append(r)
Vs,Ws,Xs,Zs = reps
print("V,W,X,Z (downstairs spellings, distinct upstairs elements):",counts,flush=True)

jobs = []
incidence = Counter()
for V in Vs.values():
    delet = [V[:j]+V[j+1:] for j in range(len(V))]
    covers = {up(b) for b in delet if down(b)==down(w)}
    assert len(covers)==1 and covers <= Ws.keys()
    W = Ws[covers.pop()]
    zw = [Z for Z in Zs if le(Z,W)]
    for X in Xs:
        if not le(X,V): continue
        marked = [Z for Z in zw if le(X,Zs[Z])]
        oldsource = le(X,W)
        incidence[(oldsource,len(marked))] += 1
        jobs.append((V,W,X,marked))
print("distinct W used:",len({W for V,W,X,m in jobs}),
      "incidence (X<=W, #compatible Z):",sorted(incidence.items()),flush=True)
jobs.sort(key=lambda t:(not bool(t[3]),t[0],Xs[t[2]]))

source = Counter()
marked_q = Counter()
zero_marked_q = Counter()
reach = Counter()
turnover = Counter()
best = None
best_key = None
done = 0
for V,W,X,marks in jobs:
    if monotonic()-start > 245: break
    D,P,Q,star = measure(X,W,V)
    source[(P.get(X,-1),Q[X])] += 1
    for Z in marks:
        marked_q[(P[Z],Q[Z])] += 1
        if not Q[X]: zero_marked_q[(P[Z],Q[Z])] += 1
    if Q[X] == 0:
        detected = {h for h in star if Q[h]>0}
        olddet = {h for h in star if P.get(h,0)>0}
        buffered = any(P[Z]>=2 for Z in marks)
        positive = max(Q.values())>0
        reach[(bool(marks),buffered,positive,len(detected))] += 1
        lost = len(olddet-detected)
        kept = len(olddet & detected)
        activated = sum(h in P and h not in olddet for h in detected)
        new = sum(h not in P for h in detected)
        turnover[(buffered,positive,lost,kept,activated,new)] += 1
        if positive:
            key = (len(detected),not buffered,not bool(marks))
            if best_key is None or key < best_key:
                best_key = key
                Y = min((h for h in D if Q[h]>0),
                        key=lambda h:(h not in marks,-P.get(h,-1),len(D[h]),D[h]))
                best = dict(V=show(V),W=show(W),X=show(D[X]),Z=show(D[Y]),
                            size_XV=len(D),dVX=30+Q[X],dVZ=30+Q[Y],
                            qWZ=P.get(Y),compatible_marked_Z=Y in marks,
                            star=sorted((show(D[h]),30+Q[h],P.get(h)) for h in star))
    done += 1

print("jobs finished/total:",done,len(jobs),"elapsed:",round(monotonic()-start,2))
print("source (qW or -1 outside W,qV):",sorted(source.items()))
print("marked triples (qWZ,qVZ), all:",sorted(marked_q.items()),
      "zero upper source:",sorted(zero_marked_q.items()))
print("zero stars (has marked chain,buffered,positive anywhere,#detectors):",sorted(reach.items()))
print("zero-star turnover (buffered,positive,lost,kept,activated old,new outside W):",
      sorted(turnover.items()))
print("best qualifying star; neighbor entries are (word,dV,qW or None):",best)
```
