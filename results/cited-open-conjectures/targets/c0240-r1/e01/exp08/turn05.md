```python
from collections import Counter
from functools import lru_cache, reduce
from itertools import combinations
from math import gcd
from operator import or_
from time import monotonic

def bits(x):
    while x:
        p = x & -x
        yield p.bit_length()-1
        x ^= p

def rot(x,t,n):
    return ((x << t) | (x >> (n-t))) & ((1 << n)-1)

def two_runs(n):
    for k in range(4,n-1):
        for a in range(1,k//2+1):
            for g in range(1,(n-k)//2+1):
                yield ((1<<a)-1) | (((1<<(k-a))-1) << (a+g))

def affine_images(n,b,units):
    k = b.bit_count()
    images = {b}
    interval = False
    for d,u in units:
        h = (rot(b,d,n)&~b).bit_count()
        if h == 1:
            interval = True
        if h != 2:
            continue
        x = sum(1 << (u*j % n) for j in bits(b))
        start = next(bits(x & ~rot(x,1,n)))
        y = rot(x,n-start,n)
        a = (y^(y+1)).bit_length()-1
        z = y >> a
        g = (z&-z).bit_length()-1
        a,g = min(a,k-a),min(g,n-k-g)
        images.add(((1<<a)-1) | (((1<<(k-a))-1) << (a+g)))
    return images,interval

class Incomplete(Exception):
    pass

def search(n,b,end):
    k = b.bit_count()
    full = (1<<n)-1
    star = 1 << (n-k)
    T = [rot(b,t,n) for t in range(n)]
    distinct = {s:t for t,s in enumerate(T)}
    extras = sorted({s&~b for s in distinct if s!=b},key=int.bit_count)
    nodes = 0

    def check():
        if monotonic() >= end:
            raise Incomplete

    @lru_cache(None)
    def sig(m):
        return sum(1<<t for s,t in distinct.items() if not s&~m)

    @lru_cache(None)
    def anchored(limit):
        seen = {0}
        for e in extras:
            if k+e.bit_count()>limit:
                break
            add = []
            for j,p in enumerate(seen):
                if not j%512:
                    check()
                q = p|e
                if k+q.bit_count()<=limit:
                    add.append(q)
            seen.update(add)
            if len(seen)>100000:
                raise Incomplete
        return tuple(sorted((b|e for e in seen if e and (b|e)!=full),
                            key=lambda x:(x.bit_count(),x)))

    def weight(x):
        return 1 << (n-x.bit_count())

    def extend(terms,m):
        delta = {m:1}
        for x,c in terms.items():
            q = x|m
            delta[q] = delta.get(q,0)-c
        gain = sum(c*weight(x) for x,c in delta.items())
        new = terms.copy()
        for x,c in delta.items():
            z = new.get(x,0)+c
            if z:
                new[x] = z
            else:
                new.pop(x,None)
        return gain,new

    @lru_cache(None)
    def domain_can_win(P):
        if sum(map(weight,P))<=star:
            return False
        if len(P)>14:
            return True
        terms = {}
        value = 0
        for m in P:
            g,terms = extend(terms,m)
            value += g
            if value>star:
                return True
        return False

    def restrict(P,s):
        if P is None or len(P)*s.bit_count()>160:
            return None
        shifts = [T[t] for t in bits(s)]
        raw = {p|v for p in P for v in shifts}
        out = []
        for x in sorted(raw,key=lambda v:(v.bit_count(),v)):
            if all(p&~x for p in out):
                out.append(x)
        return tuple(out)

    def visit(path,S,terms,count,left,P):
        nonlocal nodes
        nodes += 1
        check()
        if count>star:
            return path
        if not left or (P is not None and not domain_can_win(P)):
            return
        if P is not None and (left==1 or count==star):
            for p in P:
                if count+extend(terms,p)[0]>star:
                    return path+(p,)
            return
        if count==star:
            # One more member outside the current upset suffices. Choose one
            # witness per previous generator without enumerating all supersets.
            signs = sorted(S,key=int.bit_count)
            def outside(i,p):
                check()
                if any(not m&~p for m in path):
                    return
                if i==len(signs):
                    return path+(p,)
                if sig(p)&signs[i]:
                    return outside(i+1,p)
                for t in bits(signs[i]):
                    ans = outside(i+1,p|T[t])
                    if ans is not None:
                        return ans
            return outside(0,0)

        limit = min(n-1,n-((star-count)//left).bit_length())
        last = path[-1]
        lower = last.bit_count()
        if limit<lower:
            return
        pivot = tuple(bits(min(S,key=int.bit_count)))
        cand = set()
        for j,m in enumerate(anchored(limit)):
            if not j%256:
                check()
            if m.bit_count()<lower:
                continue
            for t in pivot:
                z = rot(m,t,n)
                if len(path)>1 and z.bit_count()==lower and z<=last:
                    continue
                if z not in cand and all(p&~z for p in path):
                    s = sig(z)
                    if all(s&a for a in S):
                        cand.add(z)
        for z in sorted(cand,key=lambda v:(v.bit_count(),v)):
            g,new = extend(terms,z)
            if count+g+(left-1)*weight(z)<=star:
                continue
            s = sig(z)
            ans = visit(path+(z,),S+(s,),new,count+g,left-1,restrict(P,s))
            if ans is not None:
                return ans

    for root in anchored(n-(star//13).bit_length()):
        s = sig(root)
        if root!=min(rot(root,n-t,n) for t in bits(s)):
            continue
        P = tuple(sorted(T[t] for t in bits(s)))
        ans = visit((root,),(s,),{root:1},weight(root),12,P)
        if ans is None:
            continue
        rows = []
        M = [0]*len(ans)
        for i,v in enumerate(ans):
            row = []
            for j in range(i+1,len(ans)):
                t = next(bits(sig(v)&sig(ans[j])))
                row.append(t)
                M[i] |= T[t]
                M[j] |= T[t]
            rows.append(row)
        N = sum((-1)**(a+1)*weight(reduce(or_,J,0))
                for a in range(1,len(M)+1) for J in combinations(M,a))
        assert N>star and all(sig(x&y) for x in M for y in M)
        return nodes,dict(n=n,B=list(bits(b)),upper_rows=rows,
                          generators=[list(bits(m)) for m in M],N=N,star=star)
    return nodes,None

# No envelope cutoff. Prioritize some prime orders: for <=7 generators a
# strict win needs a smallest generator of size <=|B|+2 containing two
# distinct translates. At prime order their difference is a unit, taking B
# by an affine map to a pattern with at most two runs.
end = monotonic()+250
order = list(range(24,33))+[37,41,43,47,33,34,35,36,53,38,39,40,59,61]
order += [n for n in range(42,80) if n not in order]
for n in order:
    seen = set()
    st = Counter()
    pending = []
    units = [(d,pow(d,-1,n)) for d in range(1,n) if gcd(d,n)==1]
    finished = True
    for b in two_runs(n):
        if monotonic()>=end:
            finished = False
            break
        if b in seen:
            continue
        images,interval = affine_images(n,b,units)
        seen.update(images)
        if interval:
            st["affine_intervals_skipped"] += 1
            continue
        try:
            nodes,win = search(n,b,min(end,monotonic()+3))
        except Incomplete:
            pending.append(b)
            continue
        st["exhausted_noninterval_classes"] += 1
        st["nodes"] += nodes
        if win:
            print("COUNTEREXAMPLE",win,flush=True)
            raise SystemExit
    print("n",n,"finished_pattern_list",finished,dict(st),
          "unfinished_classes",len(pending),"first_unfinished",pending[:4],flush=True)
    if not finished:
        break
```
