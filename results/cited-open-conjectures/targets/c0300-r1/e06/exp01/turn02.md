```python
from pathlib import Path
from collections import Counter
import json, runpy, subprocess, time

work = Path("/home/runner/work/_temp/w/ht06-duals-i7i6sdq1")
e = runpy.run_path(str(work / "experiment.py"))
start = time.monotonic()

cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using Face = array<unsigned char,3>;
using Faces = array<Face,32>;
static_assert(sizeof(Face)==3);

string key(const Faces& F, int n) {
    const int m=2*n-4;
    int at[20][20], deg[20]={}, rev[96], typ[32];
    for(int f=0;f<m;f++) for(int k=0;k<3;k++) {
        int u=F[f][k],v=F[f][(k+1)%3];
        at[u][v]=3*f+k;
        deg[u]++;
    }
    int chosen=-1, freq=1000;
    for(int f=0;f<m;f++) {
        int d[3];
        for(int k=0;k<3;k++) {
            int u=F[f][k],v=F[f][(k+1)%3];
            d[k]=deg[u];
            rev[3*f+k]=at[v][u];
        }
        sort(d,d+3);
        typ[f]=(d[0]*32+d[1])*32+d[2];
    }
    for(int f=0;f<m;f++) {
        int cnt=count(typ,typ+m,typ[f]);
        if(cnt<freq || (cnt==freq && typ[f]<chosen)) {
            freq=cnt; chosen=typ[f];
        }
    }
    string best;
    for(int f=0;f<m;f++) if(typ[f]==chosen)
      for(int k0=0;k0<3;k0++) for(int step: {1,2}) {
        int lab[32],q[32],tail=1,t=0;
        fill(lab,lab+m,-1);
        q[0]=3*f+k0;
        lab[f]=0;
        char code[96];
        for(int h=0;h<tail;h++) {
            int u=q[h]/3,k=q[h]%3;
            for(int j=0;j<3;j++,k=(k+step)%3) {
                int r=rev[3*u+k],v=r/3;
                if(lab[v]<0) { lab[v]=tail; q[tail++]=r; }
                code[t++]=char(lab[v]);
            }
        }
        assert(tail==m);
        if(best.empty() || char_traits<char>::compare(code,best.data(),t)<0)
            best.assign(code,t);
      }
    return best;
}

int main(int argc,char** argv) {
    ios::sync_with_stdio(false);
    int n=stoi(argv[1]),m=2*n-4;
    assert(6<=n && n<=15);
    unordered_map<string,Faces> out;
    Faces F{};
    while(cin.read(reinterpret_cast<char*>(F.data()),3*m)) {
        int nxt[20][20],wedge[20][20],deg[20]={},first[20];
        fill(first,first+n,100);
        for(int f=0;f<m;f++) for(int k=0;k<3;k++) {
            int u=F[f][k],v=F[f][(k+1)%3];
            nxt[u][v]=F[f][(k+2)%3]; wedge[u][v]=f;
            deg[u]++; first[u]=min(first[u],v);
        }
        for(int u=0;u<n;u++) {
            int cyc[20],v=first[u],d=deg[u];
            for(int i=0;i<d;i++) {cyc[i]=v; v=nxt[u][v];}
            assert(v==first[u]);
            for(int i=0;i<d;i++) for(int j=i+2;j<d;j++) {
                if(j-i==d-1) continue;
                Faces C=F;
                for(int h=i;h<j;h++)
                    for(auto& x:C[wedge[u][cyc[h]]]) if(x==u) x=n;
                C[m]=Face{(unsigned char)u,(unsigned char)cyc[i],(unsigned char)n};
                C[m+1]=Face{(unsigned char)n,(unsigned char)cyc[j],(unsigned char)u};
                out.try_emplace(key(C,n+1),C);
            }
        }
    }
    assert(cin.eof() && cin.gcount()==0);
    vector<decltype(out)::const_iterator> order;
    for(auto it=out.cbegin();it!=out.cend();++it) order.push_back(it);
    sort(order.begin(),order.end(),[](auto a,auto b){return a->first<b->first;});
    for(auto it:order) cout.write(reinterpret_cast<const char*>(it->second.data()),3*(m+2));
}
'''
src = work / "dual_levels.cpp"
src.write_text(cpp)
exe = work / "dual_levels"
subprocess.run(["g++", "-std=c++17", "-O3", str(src), "-o", str(exe)], check=True)

def pack(level):
    return b"".join(bytes(x for t in F for x in t) for F in level)

def faces(record):
    return tuple(zip(record[::3], record[1::3], record[2::3]))

def grow(data, n):
    result = subprocess.run([str(exe), str(n)], input=data, stdout=subprocess.PIPE,
                            check=True, timeout=100).stdout
    width = 3*(2*(n+1)-4)
    assert len(result)%width == 0
    print("primal order", n+1, "classes", len(result)//width, "elapsed seconds",
          round(time.monotonic()-start,1), flush=True)
    return result

old14 = e["load_level"](work,14)
data = grow(pack(e["load_level"](work,13)),13)
width = 3*24
assert {e["Tri"](faces(data[i:i+width])).key() for i in range(0,len(data),width)} == {
    e["Tri"](F).key() for F in old14}
print("Order-24 C++/Python canonical-class sets agree exactly.", flush=True)
for parent in (14,15):
    data = grow(data,parent)
    (work / f"level-{parent+1}.faces").write_bytes(data)

driver = r'''
from pathlib import Path
from collections import Counter
import time, json, runpy
def test_pending(work, deadline):
    e=runpy.run_path(str(work/"experiment.py"))
    for n in (15,16):
        data=(work/f"level-{n}.faces").read_bytes()
        m=2*n-4
        width=3*m
        total=len(data)//width
        log=work/f"results-{n}.jsonl"
        statuses,alphas=Counter(),Counter()
        done=0
        if log.exists():
            with log.open() as inp:
                for line in inp:
                    i,status,a,rows=json.loads(line)
                    assert i==done
                    done+=1
                    statuses[status]+=1
                    if a is not None: alphas[a]+=1
        with log.open("a",buffering=1) as out:
            for i in range(done,total):
                if time.monotonic()>=deadline:
                    print("paused",m,i,"of",total,dict(statuses),dict(sorted(alphas.items())),flush=True)
                    return
                rec=data[i*width:(i+1)*width]
                F=tuple(zip(rec[::3],rec[1::3],rec[2::3]))
                T=e["Tri"](F)
                T.check()
                if T.transitive():
                    status,rows,a="VT",None,None
                else:
                    status,rows=e["cover"](T.D)
                    a=e["alpha"](T.D)
                    alphas[a]+=1
                statuses[status]+=1
                print(json.dumps([i,status,a,rows],separators=(",",":")),file=out)
                if status not in ("VT","cover"):
                    print("LP needed:",m,i,status,flush=True)
                if (i+1)%5000==0:
                    print("progress",m,i+1,"of",total,dict(statuses),flush=True)
        print("complete dual order",m,"classes",total,"tests",dict(statuses),
              "non-VT alpha histogram",dict(sorted(alphas.items())),flush=True)
'''
(work/"batch.py").write_text(driver)
runpy.run_path(str(work/"batch.py"))["test_pending"](work,start+270)
```
