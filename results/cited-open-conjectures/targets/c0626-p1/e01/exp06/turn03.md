```python
from itertools import product, combinations_with_replacement
from collections import Counter

# T(Q) has five axis/zero capacities Q*s_i-1 on each side,
# s_i=1 except for one 2. Enlarge it by one copy of each diagonal.
# At ordinary total 12Q-11 the enlarged table has exactly 3 deletions.
# Check every such table retaining a diagonal, simultaneously for Q>=8.
def slopes(big):
    return tuple(1 + (i == big) for i in range(5))

def by_sum(bounds, target):
    return [v for v in product(*(range(a+1) for a in bounds)) if sum(v)==target]

def candidates(A,B):
    cert = []
    for j in (1,2):
        X,Y = 6-2*j,2*j
        seen = set()
        for v in by_sum(A,X):
            for w in by_sum(B,Y):
                k = tuple(a-b for a,b in zip(v[1:],w[1:]))
                if k not in seen:
                    cert.append((j,k,v,w))
                    seen.add(k)
    return cert

def witness_at_8(h,l,cert):
    # h,l order: zero, four axes, diagonal. Low axes have negative sign.
    Q = 8
    for j,k,v,w in cert:
        X,Y=(6-2*j)*Q,2*j*Q
        for d in range(h[5]+1):
            for e in range(l[5]+1):
                t = [ki*Q-d-s*e for ki,s in zip(k,(1,1,-1,-1))]
                lower = [max(0,-a) for a in t]
                upper = [min(ly,hx-a) for a,hx,ly in zip(t,h[1:5],l[1:5])]
                if any(a>b for a,b in zip(lower,upper)):
                    continue
                # W=sum of the four selected low axis counts
                M=X-d-sum(t)
                W=max(sum(lower),Y-e-l[0],M-h[0])
                if W>min(sum(upper),Y-e,M):
                    continue
                ya=lower[:]
                r=W-sum(ya)
                for i in range(4):
                    delta=min(r,upper[i]-ya[i])
                    ya[i]+=delta
                    r-=delta
                return j,k,(M-W,*(a+b for a,b in zip(ya,t)),d),(Y-e-W,*ya,e),v+(0,),w+(0,)

def check(h,l,Q,j,k,x,y):
    assert len(x)==len(y)==len(h)==len(l)==6
    assert all(0<=a<=b for a,b in zip(x+y,h+l))
    assert sum(x)==(6-2*j)*Q and sum(y)==2*j*Q
    assert tuple(x[i]-y[i]+x[5]+s*y[5] for i,s in zip(range(1,5),(1,1,-1,-1)))==tuple(Q*a for a in k)

hist=Counter()
missing=[]
for I,J in product(range(5),repeat=2):
    A,B=slopes(I),slopes(J)
    cert=candidates(A,B)
    for dels in combinations_with_replacement(range(12),3):
        h=[8*a-1 for a in A]+[1]
        l=[8*b-1 for b in B]+[1]
        c=h+l
        for i in dels:
            c[i]-=1
        if min(c)<0 or not(c[5] or c[11]):
            continue
        h,l=tuple(c[:6]),tuple(c[6:])
        assert sum(c)==12*8-11
        res=witness_at_8(h,l,cert)
        if res is None:
            missing.append((I,J,dels,h,l))
            continue
        j,k,x,y,v,w=res
        check(h,l,8,j,k,x,y)
        check(A+(0,),B+(0,),1,j,k,v,w)
        # For Q=8+t use counts x+t*v,y+t*w. Every coordinate
        # sum is exactly (8+t)*k_i and every capacity grows linearly.
        hist[h[5]+l[5],j]+=1
print("universal certificates by (diagonals remaining, j):",sorted(hist.items()))
print("missing:",len(missing),"examples:",missing[:3])
```
