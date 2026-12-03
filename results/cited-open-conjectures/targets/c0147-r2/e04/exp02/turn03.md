```python
from collections import Counter

# Encode affine integer endpoints a*p+b. All comparisons below also record
# the first integer parameter for which the eventual strict order is valid.
P = 10**6
def ab(x):
    a = (x + P//2)//P
    b = x-a*P
    assert abs(b) < 1000
    return a,b

def text(x):
    a,b = ab(x)
    return (str(b) if not a else
            ("" if a==1 else str(a))+"p"+(f"{b:+d}" if b else ""))

def investigate(mu,k,far):
    cutoff = 3 if far else 4
    def ordered(seq):
        nonlocal cutoff
        s = sorted(set(seq))
        for x,y in zip(s,s[1:]):
            a,b = ab(y-x)
            assert a>0 or (a==0 and b>0)
            if a:
                cutoff = max(cutoff,(-b)//a+1)
        return s

    base = mu[1:]+(0,) if far else (k,)+mu[1:]
    moves = ([i for i in range(1,len(mu)) if base[i]<mu[i]] if far else
             [i for i in range(1,len(mu)) if base[i]>(base+(0,))[i+1]])
    nus = [base]+[tuple(x+(1 if far else -1)*(i==j) for j,x in enumerate(base))
                  for i in moves]
    shifts = [0]+[(base[i] if far else 1-base[i]) for i in moves]
    shifts = [v-min(shifts) for v in shifts]
    events = []
    for nu in nus:
        ev = Counter()
        def interval(lo,hi,sign):
            ev[lo] += sign
            ev[hi+1] -= sign
        # The column heights and the R\C test are constant on each j-interval.
        js = ordered([1]+[w+1 for w in mu+nu])
        for lo,end in zip(js,js[1:]):
            hi = end-1
            hm = sum(w>=lo for w in mu)
            hv = sum(w>=lo for w in nu)
            assert 0<=hm-hv<=1
            for shape,h,sgn in ((mu,hm,1),(nu,hv,-1)):
                for i in range(h):
                    x = shape[i]+k*(h-i)
                    if mu[i]!=nu[i] and hm==hv:
                        x += 1-k
                    interval(x-hi,x-lo,sgn)
            for i in range(hv):
                x = k*(i+1)+1
                interval(x-hi,x-lo,1)
        events.append(ev)
    edges = ordered([1,2]+[x for ev in events for x in ev])
    assert edges[0]==1
    common = []
    residual = [[] for _ in events]
    counts = [0]*len(events)
    for lo,end in zip(edges,edges[1:]):
        counts = [c+ev[lo] for c,ev in zip(counts,events)]
        m = min(counts)
        if lo==1:
            continue
        if m:
            if common and common[-1][1]+1==lo and common[-1][2]==m:
                common[-1]=(common[-1][0],end-1,m)
            else:
                common.append((lo,end-1,m))
        for out,c in zip(residual,counts):
            if c>m:
                assert ab(end-lo)[0]==0 and end-lo<20
                out.extend(x for x in range(lo,end) for _ in range(c-m))
    assert all(c+ev[edges[-1]]==0 for c,ev in zip(counts,events))
    print("mu",tuple(map(text,mu)),"generic from p =",cutoff)
    print("common bracket intervals (lo,hi,multiplicity):",
          [(text(a),text(b),m) for a,b,m in common])
    print("signed residuals (sign,relative q-shift,bracket lengths):",
          [(-1 if i==0 else 1,text(v),list(map(text,out)))
           for i,(v,out) in enumerate(zip(shifts,residual))])

for mu in ((P+2,P,P-1),(P+2,P,2,1),(P+2,P,P-1,1),
           (P+2,P,P-1,2),(2*P+1,P,P,2,1)):
    investigate(mu,P,False)
investigate((P,3,3,2,1),3,True)
```
