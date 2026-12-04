```python
from pathlib import Path
import time, importlib.util
p = Path('/tmp/cube_star_sq_uokizhhe/stars.py')
s = p.read_text()
s = s.replace('def build(k,m):', '''def build(k,m,radius=None,active=None,pin=False):
    def keep(h):
        return ((radius is None or sum(i*n for i,n in enumerate(h))<=radius)
                and (active is None or m-h[0]<=active))''')
s = s.replace('for h in H:\n', 'for h in H:\n        if not keep(h): continue\n')
s = s.replace('if h==root else (0,1)', 'if h==root else ((1,) if pin and h==target else (0,1))')
s = s.replace('same=(b is None)', '''same=(b is None)
        top=list(rest)
        if same: top[a+2]+=1
        else: top[a+1]+=1; top[b+1]+=1
        if not keep(top): return''')
s += '''
def truncated(k,m,radius,active,pin,limit,method='highs-ds'):
    from time import monotonic
    start=monotonic()
    V,A,b,c=build(k,m,radius,active,pin)
    print((k,m,radius,active,pin),A.shape,A.nnz,flush=True)
    r=linprog(0*c if pin else c,A_eq=A,b_eq=b,bounds=(0,1),method=method,
              options={'time_limit':limit})
    print('status',r.status,'seconds',round(monotonic()-start,2),'iter',r.nit,flush=True)
    if not r.success: return r.status
    print('target',-c@r.x,'support',np.count_nonzero(r.x>1e-9),flush=True)
    if not pin:
        for D in (24,120,5040,1000000,1000000000):
            y=np.rint(D*r.eqlin.marginals).astype(np.int64)
            bound=Fraction(-int(b@y+np.minimum(D*c-A.T@y,0).sum()),D)
            if bound<1:
                print('exact upper bound',bound,flush=True)
                break
    for D in (12,24,60,120,360,720,5040,3628800):
        x=np.rint(D*r.x).astype(np.int64)
        if np.all(x>=0) and np.all(x<=D) and np.array_equal(A@x,D*b):
            print('exact primal',Fraction(-int(c@x),D),'denominator',D,flush=True)
            break
    return 0
'''
p2=p.with_name('truncated.py')
p2.write_text(s)
ns={}
exec(s,ns)
solve=ns['truncated']
for radius in (2,3,4,5,6):
    status=solve(2,5,radius,None,True,8)
    if status==2:
        solve(2,5,radius,None,False,15)
        break
for radius,active,limit in [(4,None,10),(6,None,20),(None,3,28),(8,None,45),(None,5,55),(None,None,65)]:
    status=solve(3,10,radius,active,True,limit)
    if status==2:
        solve(3,10,radius,active,False,36)
        break
```
