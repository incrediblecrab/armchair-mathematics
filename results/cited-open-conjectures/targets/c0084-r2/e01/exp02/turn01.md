```python
from collections import Counter, deque
from math import gcd

# (a,b,c,d,h,k) acts by (v1,v2) -> (a*v1+b*v2+h,c*v1+d*v2+k).
E = (1,0,0,1,0,0)
O = (0,0)

def mul(f, g):
    a,b,c,d,h,k = f
    A,B,C,D,H,K = g
    return (a*A+b*C, a*B+b*D, c*A+d*C, c*B+d*D,
            a*H+b*K+h, c*H+d*K+k)

def act(f, p):
    a,b,c,d,h,k = f
    v,z = p
    return a*v+b*z+h, c*v+d*z+k

def inv(f):
    a,b,c,d,h,k = f
    t = a*d-b*c
    assert abs(t) == 1
    return (t*d,-t*b,-t*c,t*a,t*(b*k-d*h),t*(c*h-a*k))

def reflection(f):
    a,b,c,d,_,_ = f
    return a*d-b*c == -1 and mul(f,f) == E

def direction(v,z):
    n = gcd(v,z)
    if v < 0 or (v == 0 and z < 0):
        n = -n
    return v//n,z//n

def search(name, S, dirs, rays, exponent):
    xword = "12"*((exponent+1)//2)
    S = dict(zip("012", S))
    def element(word):
        g = E
        for i in word:
            g = mul(g,S[i])
        return g
    x = element(xword)
    assert x == (-1,0,0,-1,0,0)

    # Shortest generator paths from 0 give the minimal right-coset lifts.
    word, queue = {O:""}, deque([O])
    while queue:
        p = queue.popleft()
        if len(word[p]) == 20:
            continue
        for i,s in S.items():
            r = act(s,p)
            if r not in word:
                word[r] = i+word[p]
                queue.append(r)
    layers = Counter(map(len,word.values()))
    assert all(layers[l] == 1+l//exponent for l in range(21))
    minimal = {p:element(v) for p,v in word.items()}
    assert all(g[4:] == p for p,g in minimal.items())
    refl = {p for p,g in minimal.items() if reflection(g)}
    assert refl == {p for p in word if p != O and p[0] > 0 and direction(*p) in rays}

    stats, lengths, first = Counter(), {}, {}
    for top,u in word.items():
        P = {O}
        for i in reversed(u):
            P |= {act(S[i],r) for r in P}
        if all(act(S[i],r) in P for i in "12" for r in P):
            stats["spherical"] += 1
            continue
        eligible = P & refl
        counts = {p:Counter(direction(r[0]-p[0],r[1]-p[1])
                            for r in P if r != p) for p in P}
        deg = {p:sum(c[d] for d in dirs) for p,c in counts.items()}
        assert min(deg.values()) >= len(u) and deg[top] == len(u)
        positive = {p for p in P if deg[p] > len(u)}
        category = ("base positive" if O in positive else
                    "regular" if not positive else
                    "detected by maximal neighbor" if positive & eligible else
                    "COUNTEREXAMPLE")
        stats[category] += 1
        lengths.setdefault(category,Counter())[len(u)] += 1
        if positive and O not in positive and category not in first:
            witness = min(positive, key=lambda p:(len(word[p]),word[p]))
            first[category] = (u,top,P,eligible,witness,counts,deg)
    print("\n",name,"minimal tops",len(word),"categories",dict(stats))
    print("counts by length:", {k:dict(sorted(c.items())) for k,c in lengths.items()})

    for category,(u,top,P,eligible,witness,counts,deg) in first.items():
        # Independent check directly in I_w: enumerate full group elements
        # by subwords, and test t = h*y^{-1} for every h in the interval.
        w = u+xword
        I = {E}
        for i in w:
            I |= {mul(h,S[i]) for h in I}
        assert len(I) == len(P)*2*(exponent+1) and {h[4:] for h in I} == P
        lifts = {p:mul(minimal[p],x) for p in P}
        actual = {p for p,h in lifts.items() if reflection(mul(h,inv(x)))}
        assert actual == eligible
        print(category,"u",u,"top(0)",top,"x",xword,"w",w,
              "|I_w|",len(I),"P",sorted(P),"directions in count order",dirs)
        for label,p in ([("base",O)] +
                        [("eligible",p) for p in sorted(eligible)] +
                        [("witness",witness)]):
            y = lifts[p]
            assert y in I
            iy = inv(y)
            full = sum(reflection(mul(h,iy)) for h in I)
            assert full == deg[p]+len(xword)
            print(label,"p",p,"m_p",word[p] or "e","maximal lift",word[p]+xword,
                  "direction counts",[counts[p][d] for d in dirs],
                  "d_w",full,"q_w",full-len(w))

search("C2 affine",
       [( -1,0,0,1,1,0),(0,1,1,0,0,0),(1,0,0,-1,0,0)],
       [(1,0),(0,1),(1,1),(1,-1)], {(1,0),(1,1)}, 3)
search("G2 affine",
       [(1,-1,0,-1,1,2),(-1,1,0,1,0,0),(1,0,3,-1,0,0)],
       [(1,0),(0,1),(1,1),(1,2),(1,3),(2,3)], {(1,2),(2,3)}, 5)
```
