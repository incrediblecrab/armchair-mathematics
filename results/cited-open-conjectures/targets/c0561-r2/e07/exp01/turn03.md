```python
from math import comb
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

def witness_groups(k,d):
    N=1<<k
    m=2*d+3-k
    result=[]
    for P in range(N):
        q=d+1-P.bit_count()
        raw=set()
        R=P
        while True:
            for t in range(q+1):
                u=v=0
                for I in range(N):
                    if I&P!=R: continue
                    a=d+1-I.bit_count()
                    if t<=a<=m-q+t: u|=1<<I
                    if t<=a+1<=m-q+t: v|=1<<I
                raw.add((u,v))
            if not R: break
            R=(R-1)&P
        small=[]
        for u,v in sorted(raw,key=lambda z:z[0].bit_count()+z[1].bit_count()):
            if all(a&~u or b&~v for a,b in small):
                small.append((u,v))
        result.append(small)
    return result

def wt(k,d):
    return [comb(2*d+3-k,d+1+b-I.bit_count()) for I in range(1<<k) for b in (0,1)]

# Certify all surviving d at once.  Use the weakest probe constraints (d=6)
# and round each orbit's maximum relative contribution UP to an integer.
# [lo,q-h] has lo,h independent of d: if these intervals cover [0,q]
# then the expanded intervals [lo,q+1-h] cover [0,q+1] as well.
scale=10**9
for k,end in [(5,16),(6,30)]:
    weights=[wt(k,d) for d in range(6,end+1)]
    envelope=[max((w[j]*scale+comb(2*d+3,d)-1)//comb(2*d+3,d)
                  for d,w in zip(range(6,end+1),weights)) for j in range(2<<k)]
    # Certify using a relaxation: drop *all* inter-pattern Sperner constraints.
    # Choose a probe, split by its possible missing traces, prune by allowing
    # the better remaining bit independently at every tag pattern.
    groups=witness_groups(k,6)
    N=1<<k
    pref=sum(1<<I for I in range(N) if envelope[2*I+1]>envelope[2*I])
    tabs=[]
    for b in (0,1):
        tb=[]
        for j in range(N//8):
            row=[0]*256
            for z in range(1,256):
                i=(z&-z).bit_length()-1
                row[z]=row[z&(z-1)]+envelope[2*(8*j+i)+b]
            tb.append(row)
        tabs.append(tb)
    def bound(u,v):
        a,b=u&~(v&pref),v&~(u&~pref)
        return sum(t[x] for t,x in zip(tabs[0],a.to_bytes(N//8,'little')))+sum(
                   t[x] for t,x in zip(tabs[1],b.to_bytes(N//8,'little')))
    # Use just one representative P per tag count at the root; below the
    # root all P must be considered. Do not rely on any isomorphism pruning.
    full=(1<<N)-1
    nodes=0
    worst=0
    class Limit(Exception): pass
    def prove(u,v):
        global nodes,worst
        nodes+=1
        if nodes>100000: raise Limit()
        cur=bound(u,v)
        if cur<=scale: worst=max(worst,cur);return True
        chosen=None;score=None
        for P,g in enumerate(groups):
            if nodes==1 and P&(P+1): continue
            if any(not((u&a)|(v&b)) for a,b in g):continue
            children={(u&~a,v&~b) for a,b in g}
            large=[];mx=0
            for a,b in children:
                z=bound(a,b)
                mx=max(mx,z)
                if z>scale:large.append((z,a,b))
                else:worst=max(worst,z)
            if not large:return True
            key=(len(large),mx)
            if score is None or key<score:score,chosen=key,large
        if chosen is None:return False
        return all(prove(a,b) for z,a,b in sorted(chosen,reverse=True))
    try: ans=prove(full,full)
    except Limit: ans="node budget"
    print("collective exclusion without edge constraints",k,ans,"nodes",nodes,
          "largest pruned bound / scale",worst,scale,flush=True)

# Also test each dimension against its actual target with the exact flow
# search, if the previous turn's private temporary artifact persisted.
src=Path("/tmp/sperner_tag_opt_7rymg4p8/search.cpp")
if src.is_file():
    with TemporaryDirectory(prefix="tag_threshold_") as tmp:
        tmp=Path(tmp)
        code=src.read_text().replace("best=sum(star,0);sol={star,0};",
                                     "best=target;sol={0,0};")
        code=code.replace('timeout?"INCOMPLETE":"OPTIMAL"',
                          'timeout?"INCOMPLETE":(best==target?"EXCLUDED":"OPTIMAL")')
        (tmp/"s.cpp").write_text(code)
        subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",
                        str(tmp/"s.cpp"),"-o",str(tmp/"s")],check=True)
        jobs=[" ".join(map(str,[6,d,2,comb(2*d+3,d),*wt(6,d)])) for d in range(6,31)]
        subprocess.run([str(tmp/"s")],input="\n".join(jobs)+"\n",text=True,check=True)
else:
    print("Previous solver not persistent.")
```
