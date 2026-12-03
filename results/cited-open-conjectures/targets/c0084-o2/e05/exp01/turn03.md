```python
from pathlib import Path
import sys, time, json, hashlib, ctypes as C

work = Path("lookup_c2_cshel9ab").resolve()
assert (work/"engine.py").is_file(), "Missing exact-search workspace: "+str(work)
sys.path.insert(0,str(work))
import engine as e

extra = r'''
from functools import lru_cache
import hashlib, json
from engine import *

@lru_cache(None)
def O(w,x,par):
    return order(w,x,par)

@lru_cache(None)
def R(w,x,par):
    return getregions(w,x,par)

@lru_cache(None)
def up_from(x,z):
    # Relation runs from the larger vertex z to the smaller vertex x.
    # Eliminate K from the two translation coordinates of each reflection.
    eqs=["V = Y","U = X","U+V = X+Y","U-V = X-Y"]
    branches=["[U,V] -> [X,Y] : "+eq for (rc,_,_),eq in zip(rays(x),eqs) if rc==z]
    if not branches:
        return None
    return meet(O(z,x,False),read("map","{ "+"; ".join(branches)+" }"))

def point(m):
    s=op("set_flatten","set",op("map_wrap","set",m))
    pt=op("set_sample_point","point",s)
    f=bind("point_get_coordinate_val",P,P,I,I)
    return tuple(int(Obj("val",f(pt.p,3,i)).text()) for i in range(4))

def save_top(w,par):
    key="cert_%s_%d%d"%("J" if par else "full",*w)
    doc={"top_finite_part":w,"maximal":par,"strata":[]}
    def record(label,o):
        text=o.text()
        (home/(key+"_"+label+".isl")).write_text(text)
        return hashlib.sha256(text.encode()).hexdigest()
    stats=[0,0,0]
    for x in F:
        Z,Px=R(w,x,par)
        row={"source_finite_part":x,
             "zero_sha256":record("zero_%d%d"%x,Z),
             "positive_sha256":record("pos_%d%d"%x,Px),
             "order_sha256":record("order_%d%d"%x,O(w,x,par))}
        if w==x:
            diag=read("map","{ [U,V] -> [X,Y] : X=U and Y=V"+
                      (" and "+conditions(maximal(w,"U","V")) if par else "")+" }")
            assert minus(diag,Z).empty(),("d_w(w) != length formula",w,par)
        below=hit=None
        positive_parts=[]
        for z in F:
            Pz=R(w,z,par)[1]
            b=meet(Z,compose(Pz,O(z,x,par)))
            if b.empty():
                continue
            positive_parts.append(z)
            below=union(below,b)
            if not par:
                up=up_from(x,z)
                if up is not None:
                    hit=union(hit,meet(Z,compose(Pz,up)))
        row["strict_rise_target_parts"]=positive_parts
        stats[0]+=len(positive_parts)
        if below is not None:
            stats[1]+=1
            below=co(below)
            row["below_positive_sha256"]=record("below_%d%d"%x,below)
            if par:
                # A nonmaximal lift may be the reflection image. Do not
                # test only edges between maximal representatives.
                for y in F:
                    up=up_from(x,y)
                    if up is not None:
                        Pall=R(w,y,False)[1]
                        hit=union(hit,meet(Z,compose(Pall,up)))
            fail=below if hit is None else co(minus(below,hit))
            if hit is not None:
                row["detected_sha256"]=record("hit_%d%d"%x,co(hit))
            row["miss_sha256"]=record("miss_%d%d"%x,fail)
            if not fail.empty():
                stats[2]+=1
                row["miss_sample"]=point(fail)
        doc["strata"].append(row)
    data=json.dumps(doc,sort_keys=True,indent=2)
    (home/(key+".json")).write_text(data)
    return stats,hashlib.sha256(data.encode()).hexdigest(),[
        (r["source_finite_part"],r["miss_sample"]) for r in doc["strata"] if "miss_sample" in r]
'''
(work/"search.py").write_text(extra)
import search as s

start=time.monotonic()
for par in (True,False):
    totals=[0,0,0]
    certs=[]
    complete=True
    for w in e.F:
        if time.monotonic()-start>215:
            complete=False
            break
        st,digest,miss=s.save_top(w,par)
        totals=[a+b for a,b in zip(totals,st)]
        certs.append(digest)
        print("J={a,c}" if par else "unrestricted","w part",w,
              "nonempty (w,x,z) rise strata / (w,x) rise strata / (w,x) misses:",st,
              "certificate",digest,"seconds",round(time.monotonic()-start,1),flush=True)
        if miss:
            print("SURVIVORS (x finite part; U,V,X,Y):",miss,flush=True)
            break
    print("Phase",par,"completed tops",len(certs),"of",len(e.F),"totals",totals,
          "manifest hash",hashlib.sha256("".join(certs).encode()).hexdigest(),flush=True)
    if not complete or totals[2]:
        break
```
