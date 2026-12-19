```python
from pathlib import Path
from itertools import combinations_with_replacement
from collections import Counter
import shutil, subprocess, time

# If D=max d_x>=2, take a core repair at x attaining D. A common
# s-clique uses q fringe vertices. S={x} union those q has h=q+1>=D.
# At most h core masks hit S; the repaired core vertex hits S just once.
# Hence sum_{v in S} d_v <= 2h-1, and L <= (9-D)D+2D-1 <= 29.
# D<=1 gives L<=9. Thus c=s+1<=L<=29 and e<=28 suffice for ALL s.
start = time.monotonic()
w = Path("/tmp/p6-nine-pmr5ypzq")
srcfile, db = w/"nine.cpp", w/"graphs.bin"
profiles = Counter()
for ds in combinations_with_replacement(range(10), 9):
    D = ds[-1]
    if not D:
        continue
    for h in range(D, 10):
        if D+sum(ds[:h-1]) <= 2*h-1:
            profiles[D] = max(profiles[D], sum(ds))
            break
print("Max L by D using only the maximum-degree core repair:", sorted(profiles.items()), flush=True)

if srcfile.is_file() and db.is_file():
    src = srcfile.read_text()
    old = "    for(int i=0;i<9;i++)order9[i]=i;"
    new = r'''
    // Refine all upper bounds simultaneously to a fixed point. For any
    // witness option, the number of incidences outside its fringe set
    // is bounded above by the sum of the current outside caps.
    bool changed=true;
    while(changed){
        changed=false;
        int all=0;for(int u:cap)all+=u;
        if(all<=e)return;
        for(auto &a:cond){
            if(a.y<0 && !cap[a.x])continue;
            int lim=0;
            auto stop=remove_if(a.opts.begin(),a.opts.end(),[&](U q){
                int h=pc(q)+1,outside=all,inside=0;
                for(U v=q|a.base;v;v&=v-1){int z=cap[lb(v)];outside-=z;inside+=min(z,h);}
                if(outside+min(inside,2*h-(a.y<0))<=e)return true;
                lim=max(lim,h);return false;
            });
            a.opts.erase(stop,a.opts.end());
            if(!lim && a.y>=0)return;
            for(int i:{a.x,a.y})if(i>=0 && cap[i]>lim){
                all-=cap[i]-lim;cap[i]=lim;changed=true;
            }
            if(a.y>=0)lowp[a.x][a.y]=min(lowp[a.x][a.y],lim);
        }
    }
    for(int i=0;i<9;i++)order9[i]=i;'''
    assert src.count(old)==1
    src = src.replace(old,new)
    # Pass a degree bound for each edge bin from the separate maximum-D calculation.
    old2 = "for(int i=0;i<9;i++)cap[i]=min(Cmax,add(i,-1,b[i]));"
    new2 = ("int dmax=0; int maxL[]={" + ",".join(str(profiles[i]) for i in range(10)) +
            "};for(int i=1;i<=9;i++)if(maxL[i]>e)dmax=i;\n"
            "    for(int i=0;i<9;i++)cap[i]=min(dmax,add(i,-1,b[i]));")
    assert src.count(old2)==1
    src=src.replace(old2,new2)
    cpp, exe = w/"all.cpp", w/"all"
    cpp.write_text(src)
    subprocess.run([shutil.which("c++") or "g++","-O3","-std=c++17",str(cpp),"-o",str(exe)],check=True)
    print("All s: e then B, B after caps, degree leaves, degrees after bounds, mask multisets,"
          " full local pass, free, saturated",flush=True)
    try:
        subprocess.run([str(exe),str(db),"29","0","28"],check=True,
                       timeout=max(1,270-int(time.monotonic()-start)))
    except subprocess.TimeoutExpired:
        print("cutoff; only completed bins count",flush=True)
else:
    print("Previous binary graph database and source did not persist.",flush=True)
```
