```python
from collections import Counter
from math import comb

# Independent exhaustiveness check of the handoff from pair cuts to
# single-term lift cuts. No orbit generator, stabilizer, or weights.
# Translate the entire sequence so the divided pair sums B contain 0;
# an invertible binary map (which lifts mod 4) puts a basis of B at e_i.
# In affine dimension d, enumerate EVERY superset of this fixed frame.
def frame_check():
    counts = {n: Counter() for n in range(8,15)}
    for d in (3,4,5):
        h = 1 << d
        frame = [0]+[1 << j for j in range(d)]
        extra = [x for x in range(h) if x not in frame]
        # Permute the bit positions of a restricted-sum layer by xor x.
        tab = [[tuple(sum(1 << ((8*j+k)^x) for k in range(8) if b>>k&1)
                      for b in range(256)) for j in range(4)] for x in range(h)]
        def extend(dp,x):
            a,b,c,e = tab[x]
            return (1,)+tuple(w | a[v&255] | b[(v>>8)&255] |
                              c[(v>>16)&255] | e[v>>24]
                              for v,w in zip(dp,dp[1:]))
        def discharge(n,dp):
            o = 35-2*n
            full = {l for l in range(4,21,2) if dp[10-l//2].bit_count()==h}
            if d==5:
                if o>=9 and 4 in full:
                    return "four singles"
                if any(l>=6 and o>=l+5 for l in full):
                    return "Sidorenko singles"
            # Quotient C4^(5-d) + C2^d, with length in C_m.
            for m in (2,4,8,16):
                D = 15-2*d+m
                ls = set(range(m,D+1,m))-{2}
                if o>=D and ls and ls<=full:
                    return "Davenport singles"
            if o in (17,19):
                if d==5 and h-dp[4].bit_count()<=2:
                    return "three distinct 12-single carries"
                if d==4 and 12 in full:
                    return "12-single carry hits linear hyperplane"
                if d==4 and o==19 and 10 in full:
                    return "10-single carry hits affine hyperplane"
                if d==3 and o==19 and {6,10,14,18}<=full:
                    return "2 mod 4 singles hit codimension two"
            return "UNRESOLVED"
        actual = Counter()
        def visit(n,lo,dp):
            if dp[10]&1:
                for k in range(max(n,8),min(14,n+len(extra)-lo)+1):
                    q = comb(len(extra)-lo,k-n)
                    counts[k]["ten complete pairs"] += q
                    actual[k] += q
                return
            if n>=8:
                reason = discharge(n,dp)
                counts[n][reason] += 1
                actual[n] += 1
            if n<14:
                for i in range(lo,len(extra)):
                    visit(n+1,i+1,extend(dp,extra[i]))
        dp = (1,)+(0,)*10
        for x in frame:
            dp = extend(dp,x)
        visit(len(frame),0,dp)
        for n in range(8,15):
            assert actual[n] == comb(len(extra),n-len(frame))
    for n,C in counts.items():
        print("Pairs",n,"odd classes",35-2*n,"frame-normalized sets",
              sum(C.values()),"disposition",dict(C),flush=True)
        assert not C["UNRESOLVED"]
    assert set(counts[14]) <= {"ten complete pairs"}
frame_check()
```
