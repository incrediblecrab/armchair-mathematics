```python
from collections import Counter
from itertools import product

def witness(p, m, caps, wts):
    r = m*p + 1
    D = r*(p-1) + 1
    k = D//p
    N = r+1
    blocks = [(i,j) for i,cap in enumerate(caps) for j in (0,1) if cap[j]>=p]
    b = len(blocks)
    take = [[0,0] for _ in caps]
    t = 0

    if b:
        if b >= k:
            used = blocks[:k]
            tag = "at least k pure p-blocks"
        else:
            rem = [[x%p,y%p] for x,y in caps]
            pairs = sum(min(z) for z in rem)
            need = (k-b+(b%2==0))*p//2
            used = blocks[:]
            if b%2:
                assert pairs >= need
                tag = "odd block count plus pairs"
            elif pairs >= need:
                used.pop()
                tag = "even block count, omit any one"
            else:
                assert b == k-1 and need == p
                assert pairs == 1+sum(p-1-max(z) for z in rem)
                good = [(i,j) for i,j in blocks if rem[i][1-j]==p-1]
                assert len({i for i,j in good}) >= 2
                restore = next((i,j) for i,j in good if pairs>min(rem[i]))
                used.remove(restore)
                tag = "restore one specific p-block"
        for i,j in used:
            take[i][j] += p
    else:
        deficits = [2*(p-1)-x-y for x,y in caps]
        assert sum(deficits) == 2*p-3
        restricted = [i for i,(x,y) in enumerate(caps) if x+y < p-1]
        assert len(restricted)<=1
        t = 1
        if restricted:
            i = restricted[0]
            x,y = caps[i]
            assert x+y>=1
            t = ((1 if x else -1)*pow(wts[i],-1,p))%p
        short = (p-1)//2
        diff = [((w*t+short)%p)-short for w in wts]
        alt = lambda d: d-p if d>0 else d+p
        forced = 0
        for i,(x,y) in enumerate(caps):
            if not -y<=diff[i]<=x:
                diff[i]=alt(diff[i])
                assert -y<=diff[i]<=x and deficits[i]>=(p+1)//2
                forced+=1
        assert forced<=3
        if (sum(map(abs,diff))-D)%2:
            i = deficits.index(0)
            diff[i] = alt(diff[i])
        mu = sum(map(abs,diff))
        upper = sum(abs(d)+2*min(x-max(d,0),y-max(-d,0))
                    for d,(x,y) in zip(diff,caps))
        assert mu <= (N+4)*short
        assert upper >= 2*N*(p-1)-mu-2*(2*p-3)
        assert mu<=D<=upper and (D-mu)%2==0
        take = [[max(d,0),max(-d,0)] for d in diff]
        tag = "nonzero circuit residue"

    left = D-sum(x+y for x,y in take)
    assert left>=0 and left%2==0
    pairs = left//2
    for z,(x,y) in zip(take,caps):
        n = min(pairs,x-z[0],y-z[1])
        z[0]+=n
        z[1]+=n
        pairs-=n
    assert pairs==0
    assert sum(a+b for a,b in take)==D
    assert all(0<=a<=x and 0<=b<=y for (a,b),(x,y) in zip(take,caps))
    assert all((a-b-w*t)%p==0 for (a,b),w in zip(take,wts))
    return tag,t,take

def check(p,m):
    r=m*p+1
    D=r*(p-1)+1
    h=2*p-2
    hist=Counter()
    for s in range(1,r):
        for A,B,F,H in product(range(h+1),repeat=4):
            d=2*D-1-s*(A+B)-(r-s)*(F+H)
            if not 2<=d<=2*h or min(A,B,F,H)>=p-1:
                continue
            for C in range(max(0,d-h),min(d,h)+1):
                E=d-C
                caps=[(A,B)]*s+[(F,H)]*(r-s)+[(C,E)]
                heavy=max(A,B,F,H,C,E)>=p
                for w in ([2] if heavy else range(2,p-1)):
                    tag,t,take=witness(p,m,caps,[-1]*s+[-w]*(r-s)+[1])
                    if heavy:
                        assert all((a-b)%p==0 for a,b in take)
                    hist[tag]+=(p-3 if heavy else 1)
    print("verified multiplicity witnesses",p,m,sum(hist.values()),dict(hist),flush=True)

for p,m in [(5,2),(7,2)]:
    check(p,m)

p,m,s,w=5,2,8,2
print("restoration example (axis order: 8 class 1, 3 class 2, diagonal):",
      witness(p,m,[(5,4)]*8+[(4,0)]*3+[(4,1)],[-1]*8+[-w]*3+[1]))
```
