```python
from pathlib import Path
src = r'''
from ag_gap2_experiment import *
from functools import lru_cache

lines=list(C(range(8),2))
planes=[tuple(range(4)),tuple(range(4,8))]+[
    e+tuple(4+q for q in f) for i,e in enumerate(E) for f in F[i]]
inc=np.array([[set(e)<=set(H) for H in planes] for e in lines],dtype=int)
il=[lines.index(e) for e in E]
ol=[lines.index(tuple(4+q for q in f)) for f in E]
tl={(p,q):lines.index((p,4+q)) for p,q in product(range(4),repeat=2)}
assert np.all(inc.sum(axis=1)==3)
st=np.array([[int(p in e and set(e)<=set(H)) for e in lines]
             for H in planes for p in H])
dis=np.array([[int(e==u or e==v) for e in lines] for H in planes
              for u,v in C(list(C(H,2)),2) if not set(u)&set(v)])
assert dis.shape==(42,28)
def profiles(h):
    rows=[]
    def visit(x):
        if len(x)==6:
            rows.append(tuple(x)); return
        i=len(x)
        upper=h
        for group in stars+pairs:
            if i in group:
                upper=min(upper,h-sum(x[j] for j in group if j<i))
        for t in range(upper+1): visit(x+[t])
    visit([])
    return np.array(rows,dtype=int)

def finite(h, stash=True):
    a=h+2
    X=profiles(h)
    base=h*(h-1)//2-np.sum(X*(X-1)//2,axis=1)
    cache={}
    cnt=Counter()
    rem=[]
    for (off,l,m),(s,tr,o,g) in branches(True):
        if g>h: continue
        key=(l,m)
        if key not in cache:
            P=base+X@l+m*(1-h)
            u=np.where(P<0)[0]
            cache[key]=X[u],P[u]
        x,pp=cache[key]
        ok=np.all(x@A.T<=h*slope+off,axis=1)
        x,pp=x[ok],pp[ok]
        if len(x)==0: continue
        cnt["projected negative"]+=len(x)
        c=np.column_stack([np.full(len(x),h), np.full(len(x),g),
                           np.repeat(x,2,axis=1)+np.ravel(s)])
        # Least possible unmarked line heights. Raising an unmarked 0 to 1
        # can only decrease volume when delta at 0 was nonnegative; all
        # interval demands except the already enforced line cut only tighten.
        b=np.maximum(0,(c@inc.T-a+1)//2)
        b[:,il]=x
        marked=[tl[t] for t in tr]+([ol[E.index(o)]] if o else [])
        cap=np.ones(28,dtype=int)
        cap[il]=h
        cap[marked]=2
        ok=np.all(b<=cap,axis=1)
        b[:,marked]=2
        delta=a+2*b-c@inc.T
        ok &= np.all(delta>=0,axis=1)
        # Necessary point stars and disjoint-edge packing inside every plane.
        ok &= np.all(b@st.T<=np.repeat(c,4,axis=1),axis=1)
        ok &= np.all(b@dis.T<=np.repeat(c,3,axis=1),axis=1)
        b,c,delta,pp=b[ok],c[ok],delta[ok],pp[ok]
        cnt["line and plane cuts"]+=len(b)
        if not len(b): continue
        vol=a**3-(c**3).sum(1)+(2*b**3-3*delta*b**2).sum(1)
        P=(a-1)*(a-2)*(a-3)//6-(c*(c-1)*(c-2)//6).sum(1)+(
          (1-delta)*(b*(b-1)//2)+2*(b*(b-1)*(b-2)//6)).sum(1)
        assert np.array_equal(P,pp)
        cnt["positive volume"]+=int((vol>0).sum())
        if stash:
            for j in np.flatnonzero(vol>0):
                rem.append((int(vol[j]),int(pp[j]),b[j].copy(),c[j].copy()))
    return cnt,rem
'''
Path("ag_gap2_finite.py").write_text(src)
exec(src)
for h in range(9):
    cnt,rem=finite(h)
    print("h",h,dict(cnt),"first" if rem else "",rem[:1],flush=True)
```
