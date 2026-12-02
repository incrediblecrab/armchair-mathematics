```python
from pathlib import Path
from tempfile import mkdtemp
from collections import Counter
import os, shutil, subprocess, time

work = Path(mkdtemp(prefix="axis41-", dir=".")).resolve()
print("workspace", work, flush=True)
src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
constexpr int p=41;
constexpr U all=(1ULL<<p)-1;
int k,lim,iv[p],sl[81][81],a[11],best[42],rootCount;
U base,axis,stabilizer;
unsigned long long orbits=0;
ofstream out;
struct P {int x,y; U need;};
P core[42];
vector<P> witness[42],pool[42];
inline int pc(U m){return __builtin_popcountll(m);}
inline U bit(int s){return 1ULL<<s;}
inline U rot(U m,int s){return ((m<<s)&all)|(m>>(p-s));}
inline int slope(const P& u,const P& v){return sl[u.x-v.x+40][u.y-v.y+40];}
inline U sb(int s){return s==p?0:bit(s);}

bool lineOK(const P& q,int n) {
    unsigned char count[42]={};
    for(int i=0;i<k;i++) count[sl[q.x-a[i]+40][q.y+40]]=1;
    for(int i=0;i<n;i++) if(++count[slope(q,core[i])]>=k) return false;
    return true;
}
void dfs(int n,U used) {
    int d0=pc(used);
    for(int d=d0;d<=lim;d++) if(n>best[d]) {
        best[d]=n;
        witness[d].assign(core,core+n);
    }
    auto &v=pool[n];
    int N=int(v.size());
    if(n+N<=best[d0]) return;
    if(N<=32) {
        int freq[42]={}, total=0;
        for(auto q:v) ++freq[pc(q.need)];
        bool useful=false;
        for(int d=d0;d<=lim;d++){
            total+=freq[d];
            if(n+total>best[d]){useful=true;break;}
        }
        if(!useful) return;
    }
    for(int i=0;i<N;i++) {
        if(n+N-i<=best[d0]) break;
        P q=v[i];
        if(n+N-i<=best[pc(q.need)] || !lineOK(q,n)) continue;
        core[n]=q;
        auto &next=pool[n+1]; next.clear();
        for(int j=i+1;j<N;j++) {
            P z=v[j];
            z.need |= q.need | sb(slope(q,z));
            if(pc(z.need)<=lim) next.push_back(z);
        }
        dfs(n+1,q.need);
    }
}

void one() {
    U m=0; for(int i=0;i<k;i++) m|=bit(a[i]);
    U st=0;
    for(int i=0;i<k;i++) if(a[i]) {
        int s=iv[a[i]]; U mm=0;
        for(int j=0;j<k;j++) mm|=bit(a[j]*s%p);
        if(mm<m) return;
        if(mm==m) st|=bit(s);
    }
    ++orbits; axis=m; stabilizer=st;
    base=0; for(int i=0;i<k;i++) base|=bit((p-a[i])%p);
    vector<P> initial;
    if(axis&1) {
        for(int s=1;s<p;s++) if(st&bit(s)) initial.push_back({0,s,0});
    } else initial.push_back({0,1,0});
    for(int d=k;d<=lim;d++){best[d]=int(initial.size());witness[d]=initial;}
    core[0]={0,1,base}; auto &v=pool[1]; v.clear();
    for(int y=1;y<p;y++){
        U scaled=0;
        for(int j=0;j<k;j++) scaled|=bit((p-a[j])*iv[y]%p);
        for(int shift=0;shift<p;shift++){
            int x=shift*y%p;
            if(y==1 && x==0) continue;
            P q{x,y,0};
            q.need=base | rot(scaled,shift) | sb(slope(q,core[0]));
            if(pc(q.need)<=lim) v.push_back(q);
        }
    }
    sort(v.begin(),v.end(),[](P x,P y){return pc(x.need)<pc(y.need);});
    dfs(1,base);
    out<<axis<<" "<<stabilizer;
    for(int d=k;d<=lim;d++) out<<" "<<best[d];
    out<<" |";
    for(int d=k;d<=lim;d++) {
        out<<" ;";
        for(auto q:witness[d]) out<<" "<<q.x+41*q.y;
    }
    out<<"\n";
}
void gen(int i,int low,int sum) {
    if(i==k-1){
        int x=(p-sum%p)%p;
        if(x>=low && x!=1){a[i]=x;one();}
        return;
    }
    for(int x=low;x<=p-(k-i);x++) if(x!=1){
        a[i]=x;gen(i+1,x+1,sum+x);
    }
}
int main(int argc,char**argv){
    if(argc!=4) return 2;
    k=atoi(argv[1]);lim=atoi(argv[2]);out.open(argv[3]);
    if(!out) return 3;
    for(int s=1;s<p;s++) for(int t=1;t<p;t++) if(s*t%p==1) iv[s]=t;
    for(int x=-40;x<=40;x++) for(int y=-40;y<=40;y++)
        sl[x+40][y+40]=y?(x+p)*iv[(y+p)%p]%p:p;
    a[0]=1; gen(1,0,1);out.close();if(!out)return 4;
    cout<<orbits<<"\n";
}
"""
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc, "No C++ compiler; use a Python implementation in the next run."
(work/"cap.cpp").write_text(src)
subprocess.run([cc,"-std=c++17","-O3","-DNDEBUG","-march=native",
                str(work/"cap.cpp"),"-o",str(work/"cap")],check=True)
deadline=time.monotonic()+245
for k,d in [(3,9),(4,9),(5,9),(6,9),(7,9),(8,9),(9,10)]:
    path=work/f"k{k}d{d}.txt"
    t=time.monotonic()
    if deadline-t<1: break
    try:
        res=subprocess.run([str(work/"cap"),str(k),str(d),str(path)],
                           check=True,capture_output=True,text=True,timeout=deadline-t)
    except subprocess.TimeoutExpired:
        print("INCOMPLETE",k,d,flush=True)
        break
    hist=Counter()
    for line in path.open():
        head,tail=line.split("|")
        M,st,*caps=map(int,head.split())
        hist[tuple(caps)]+=1
        if sum(hist.values())<=3:
            A=[(x,0) for x in range(41) if M>>x&1]
            for j,part in enumerate(tail.split(";")[1:]):
                W=[(u%41,u//41) for u in map(int,part.split())]
                S=A+W
                assert len(W)==caps[j] and len(set(S))==k+caps[j]
                dirs=set()
                for ix,(x,y) in enumerate(S):
                    incidence=Counter()
                    for z,h in S:
                        if (x,y)==(z,h): continue
                        slope=41 if h==y else (x-z)*pow((y-h)%41,-1,41)%41
                        incidence[slope]+=1;dirs.add(slope)
                    assert max(incidence.values())<k
                assert len(dirs)<=k+j+1
    assert sum(hist.values())==int(res.stdout)
    pareto=sorted(s for s in hist if not any(t!=s and all(x<=y for x,y in zip(s,t))
                                              for t in hist))
    print("complete",k,d,"orbits",sum(hist.values()),"distinct signatures",len(hist),
          "Pareto (capacities,number of axes)",[(s,hist[s]) for s in pareto],
          "seconds",round(time.monotonic()-t,1),flush=True)
```
