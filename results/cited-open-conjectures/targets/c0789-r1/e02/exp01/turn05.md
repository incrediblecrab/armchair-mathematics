```python
from itertools import permutations, product
from collections import Counter
import os, shutil, tempfile
import numpy as np

def decode(s, offset=0):
    return np.array([[int(x)-offset for x in row] for row in s.split("/")], dtype=np.int16)

m0 = "1012343/2134013/1340132/2403131/1233410/2311304/5121221"
m4 = "1032143/0312431/3102314/2225111/3411032/4131320/1341203"
m5 = "1212125/2112251/1122512/2225111/5211212/2151122/1521221"
q0 = "4345634/5443340/4433265/5330424/4504323/5024233/4454114"
q4 = "4345436/3441364/4231623/5512224/6344341/3462213/4032134"
qs5 = """
4343456/3443504/4455441/3530442/6342123/5404433/4032532
4343456/5425124/4413623/3530224/6342341/3464413/4032314
4343456/5443304/4435043/5330242/4544541/5204433/4054332
4343456/5445142/4433641/3350242/6122323/3402253/4632314
4345436/3441364/4231623/5512224/6344341/3462213/4032134
4345436/3441364/4231623/5514442/6342123/3464431/4034352
4345436/3443562/4453043/3350424/6122343/5444411/4612334
4345436/5443362/4253023/5330424/4144521/5204233/4634312
4543436/3423562/4455421/5330422/6324143/3404413/4034534
4543436/3445362/4213643/3350442/6322143/5444411/4054334
4543436/3445362/4433621/3530242/6142343/5404233/4454112
4543436/5423362/4435023/3530222/6142323/3464431/4414512
4545454/3443504/4433025/5330444/6324321/3462231/4054334
4545454/5221544/4451241/5154224/4522125/5424411/4214152
4545454/5225124/4451225/5512422/4122545/5242251/4254512
4545454/5241542/4255221/5114244/4522141/5442215/4414512
4545454/5245122/4251245/5512224/4124525/5222451/4452512
4545454/5421144/4215241/5152442/4522521/5224415/4454112
4545454/5421524/4215225/5152244/4124541/5444211/4412152
4545454/5441142/4415221/5154422/4124145/5422415/4212552
4545454/5441522/4411245/5114442/4524121/5244215/4252152
4545454/5443304/4233045/3350444/6322341/3402435/4034534
""".split()
C = np.array([np.multiply(p,s) for p in permutations(range(1,8))
              if next(x for x in p if x in (1,2,4,7))==1
              for s in product((1,-1), repeat=7) if s[p.index(1)]==1],dtype=np.int16)
assert C.shape==(80640,7)
profiles=set()
for ms,qs in [(m0,q0),(m4,q4)]+[(m5,q) for q in qs5]:
    m,q=decode(ms),decode(qs,3)
    assert np.array_equal(q@q.T,16*np.eye(7)) and np.all(abs(q)<=m) and np.all((q-m)%2==0)
    d=C@q.T%15
    take=(np.sort(np.minimum(d,15-d),axis=1)==np.arange(1,8)).all(axis=1)
    c,d0=C[take],d[take]
    images=[]
    for u in (1,2,4,7):
        a,b=c*u%15,d0*u%15
        cp=np.argsort(np.minimum(a,15-a),axis=1)
        rp=np.argsort(np.minimum(b,15-b),axis=1)
        ix=(rp[:,:,None],cp[:,None,:])
        w=q[ix]*np.where(np.take_along_axis(a,cp,axis=1)<8,1,-1)[:,None,:]
        w*=np.where(np.take_along_axis(b,rp,axis=1)<8,1,-1)[:,:,None]
        assert np.all(w@np.arange(1,8)%15==np.arange(1,8))
        codes=(8*m[ix]+w+3).astype('u1').reshape(-1,49)
        images.append([r.tobytes() for r in codes])
    profiles.update(map(min,zip(*images)))

units=(1,2,4,7)
def transform(r,u):
    result=[0]*7
    d=sum(j*((v%8)-3) for j,v in enumerate(r,1))%15
    row_sign=1 if (u*d)%15<8 else -1
    for j,v in enumerate(r,1):
        a=u*j%15
        result[min(a,15-a)-1]=8*(v//8)+3+row_sign*(1 if a<8 else -1)*(v%8-3)
    return bytes(result)
from functools import lru_cache
@lru_cache(None)
def rowrep(r):
    return min(transform(r,u) for u in units)
rows=Counter()
patterns=Counter()
for p in profiles:
    rr=[rowrep(p[i:i+7]) for i in range(0,49,7)]
    rows.update(rr)
    patterns[tuple(sorted(max(v//8 for v in r) for r in rr))]+=1
print("distinct full physical profiles modulo units and row directions:",len(profiles))
print("profile counts by sorted row maxima:",dict(patterns))
print("distinct unit-normalized seed tasks:",len(rows))
types=Counter()
for r in rows:
    types[tuple(sorted((v//8,abs(v%8-3)) for v in r))]+=1
for t,n in types.most_common():
    print("seed-task type",t,"distinct rows",n)
print("available native compiler:",shutil.which("g++") or shutil.which("clang++"))
work=tempfile.mkdtemp(prefix="rotation15-")
with open(os.path.join(work,"profiles.bin"),"xb") as f:
    for p in sorted(profiles):
        f.write(p)
print("profile checkpoint:",work,flush=True)
```
