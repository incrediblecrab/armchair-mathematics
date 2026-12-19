```python
from collections import Counter
from functools import lru_cache
from math import comb, lcm
from time import monotonic

# Finish the off-central profiles at size 109. After complementing, the
# only exceptional members are a triples and c five-sets. Fix these first;
# their upper/lower four-shadows are disjoint and consist of forced holes.
# All earlier missing-triple branches were excluded, so only four-probes
# need bonuses. No invariance is imposed on the rank-four selections.
N, q, cutoff = 511, 109, 4284
R = int.bit_count
L = [s for s in range(512) if R(s)==4]
T = [s for s in range(512) if R(s)==3]
F = [s for s in range(512) if R(s)==5]
lb = {s:1<<i for i,s in enumerate(L)}
eb = {s:1<<i for i,s in enumerate(T+F)}
sh = {s:sum(lb[z] for z in L if (z&s) in (s,z)) for s in T+F}

def indices(x):
    while x:
        b = x&-x
        yield b.bit_length()-1
        x ^= b

def subs(s):
    t = s
    while True:
        yield t
        if not t:
            return
        t = (t-1)&s

@lru_cache(None)
def kk(n,r):
    z = 0
    for i in range(r,0,-1):
        if not n:
            break
        v = i
        while comb(v+1,i)<=n:
            v += 1
        n -= comb(v,i)
        z += comb(v,i-1)
    return z

rows = []
for s in L:
    row = [(sum(lb[z] for z in L if z&s==t),sum(eb[z] for z in T+F if z&s==t),84)
           for t in subs(s)]
    rows.append(row+[(lb[s],eb[N^s],42)])

def refine(cells,s):
    return tuple(v for u in cells for v in (u&s,u&~s) if v)

@lru_cache(maxsize=20000)
def reps(cells,r):
    # For each ordered-row stabilizer orbit, the minimum mask takes the
    # lowest available bits of each cell. A lexicographically least
    # sorted representative of a family has this property at every row.
    out = []
    for s in T if r==3 else F:
        if all(not (s&u) or not (u&~s) or
               (s&u).bit_length()<=((u&~s)&-(u&~s)).bit_length() for u in cells):
            out.append(s)
    return tuple(out)

def run(a,c,seconds=33):
    h = 17+a+c
    st, spare = Counter(),Counter()
    peak = [-1,-1]
    candidate = []
    deadline = monotonic()+seconds

    def tick(key):
        st[key] += 1
        if st[key]%128==1 and monotonic()>deadline:
            raise TimeoutError

    def examine(tr,fi,H,low):
        tick("exceptional placements")
        k0 = h-R(H)
        spare[k0] += 1
        fixed = sum(eb[z] for z in tr+fi)
        rr = [[(f&~H,w) for f,g,w in row if not fixed&g and R(f&~H)<=k0]
              for row in rows]
        scale = lcm(*range(1,k0+1)) if k0 else 1
        # A shattered, unanchored four-set must lie in the lower shadow
        # of a selected five-set, and its complement must not be selected.
        tcap = sum(bool(low&lb[s]) and N^s not in fi for s in L)
        seen = set()
        def visit(X):
            if X in seen or candidate:
                return
            seen.add(X)
            tick("dual nodes")
            k = k0-R(X)
            base = missing = ind = possible = 0
            price,mp = [0]*126,[0]*126
            branch = set()
            for row in rr:
                opts = [(f&~X,w) for f,w in row if R(f&~X)<=k]
                z = max((w for f,w in opts if not f),default=0)
                base += z
                missing += z==84
                possible += any(w==84 for f,w in opts)
                ind += max((w for f,w in opts),default=0)
                local,mlocal = {},{}
                for f,w in opts:
                    if w<=z:
                        continue
                    branch.add(f)
                    unit = scale//R(f)
                    for i in indices(f):
                        local[i] = max(local.get(i,0),(w-z)*unit)
                        if w==84:
                            mlocal[i] = max(mlocal.get(i,0),unit)
                for i,v in local.items():
                    price[i] += v
                for i,v in mlocal.items():
                    mp[i] += v
            mu = min(possible,missing+sum(sorted(mp,reverse=True)[:k])//scale)
            ub = min(ind,base+sum(sorted(price,reverse=True)[:k])//scale,
                     42*(2*mu+tcap))
            if mu<11 or ub<=cutoff:
                st["missing cut" if mu<11 else "bonus cut"] += 1
                peak[1] = max(peak[1],mu)
                if mu>=11:
                    peak[0] = max(peak[0],ub)
                return
            if base>cutoff and missing>=11:
                holes = H|X
                for i in range(126):
                    if R(holes)==h:
                        break
                    holes |= 1<<i
                B = set(tr+fi)|{s for s in L if not holes&lb[s]}
                assert len(B)==q and all(i==j or i&j!=i for i in B for j in B)
                hh = [sum(len({z&s for z in B})==1<<i for s in range(512) if R(s)==i)
                      for i in range(10)]
                t4 = sum(s not in B and N^s not in B and len({z&s for z in B})==16
                         for s in L)
                D252 = sum(x*y for x,y in zip((252,224,189,144,84),hh))-252*q
                assert 42*t4>D252 and 126-hh[4]>=11
                candidate.append((sorted(B),hh,t4,D252,31752+42*t4-D252))
                return
            mins = []
            for f in sorted(branch,key=lambda f:(R(f),f)):
                if not any((g&f)==g for g in mins):
                    mins.append(f)
                    visit(X|f)
        visit(0)

    def five(tr,fi,cells,up,low,allowed):
        tick("five prefixes")
        rem = c-len(fi)
        if not rem:
            examine(tr,fi,up|low,low)
            return
        k = h-R(up)-R(low)
        last = fi[-1] if fi else -1
        opts = [z for z in allowed if z>last and R(sh[z]&~low)<=k]
        if len(opts)<rem:
            return
        D = sum(sorted(R(sh[z]&~low) for z in opts)[:rem])
        # Distinct five-sets share at most one four-shadow member.
        if D-comb(rem,2)>k or D*D>k*(D+rem*(rem-1)):
            return
        orbit = set(reps(cells,5))
        for z in opts:
            if z in orbit:
                five(tr,fi+(z,),refine(cells,z),up,low|sh[z],opts)
                if candidate:
                    return

    def triples(tr,cells,up):
        tick("triple prefixes")
        if R(up)+kk(c,5)>h:
            return
        if len(tr)==a:
            allowed = [z for z in F if all(z&t!=t for t in tr)]
            five(tr,(),cells,up,0,allowed)
            return
        for z in reps(cells,3):
            if not tr or z>tr[-1]:
                triples(tr+(z,),refine(cells,z),up|sh[z])
                if candidate:
                    return
    try:
        if not c:
            # There is no full witness for an unanchored four-probe.
            st["t4 identically zero"] = 1
        else:
            triples((),(N,),0)
        status = "credit failure" if candidate else "excluded"
    except TimeoutError:
        status = "unfinished"
    print("profile",(a,q-a-c,c,0),status,dict(st),"spare-hole counts",dict(spare),
          "peak pruned [bonus with missing cut,missing count]",peak,flush=True)
    if candidate:
        print("masks,h[0..9],t4,252D9,score",candidate[0],flush=True)

for a,c in [(4,0),(5,0),(6,0),(7,0),(3,1),(2,2)]+[(1,c) for c in range(3,8)]:
    run(a,c)
```
