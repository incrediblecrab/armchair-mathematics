```python
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run, PIPE, TimeoutExpired
from time import monotonic

src = r"""
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
#include <limits>
#include <boost/multiprecision/cpp_int.hpp>
using namespace std;
using boost::multiprecision::cpp_int;
using U = uint64_t;
struct XY { int x,y; };
struct Node { U word; unsigned parent; };
struct Level { vector<int> pos; vector<Node> nodes; };
int p;
U pw[34];
XY add(XY a,XY b) {
    int x=a.x+b.x,y=a.y+b.y;
    return {x>=p?x-p:x,y>=p?y-p:y};
}
XY neg(XY a) { return {a.x?p-a.x:0,a.y?p-a.y:0}; }
unsigned key(XY a) { return unsigned(a.x*p+a.y); }
unsigned mix(unsigned x) { x^=x>>16; x*=0x7feb352dU; return x^(x>>15); }
vector<XY> table(const vector<int>& pos,int l,int r,const vector<XY>& col) {
    vector<XY> a(pw[r-l]);
    int m=1;
    for(int i=l;i<r;++i,m*=3) {
        XY u=col[pos[i]],v=neg(u);
        for(int j=0;j<m;++j) { a[j+m]=add(a[j],u); a[j+2*m]=add(a[j],v); }
    }
    return a;
}
template<class F> void each(const vector<XY>& low,const vector<XY>& high,F f) {
    unsigned code=0;
    for(XY a:high) for(XY b:low) f(code++,add(a,b));
}
bool prime(int x) {
    if(x<2) return false;
    for(int i=2;i*i<=x;i++) if(x%i==0) return false;
    return true;
}
void solve(int t) {
    const int n=8197,h=4098;
    vector<Level> levels;
    int old=t;
    cout<<"t="<<t;
    for(int r=t;r<=h;r++) {
        p=n-r;
        if(!prime(p)) continue;
        vector<int> inv(r+2,1);
        for(int j=2;j<=r;j++) inv[j]=p-(long long)(p/j)*inv[p%j]%p;
        vector<XY> col(r+1);
        int u=1;
        for(int k=0;k<=r;k++) {
            int z=(r-2*k)%p;
            col[k]={u,int((long long)u*z%p*z%p)};
            if(k<r) u=(long long)(p-u)*(r-k)%p*inv[k+1]%p;
        }
        vector<XY> prev(1,col[t]);
        for(const auto& level:levels) {
            vector<vector<XY>> chunks;
            int m=level.pos.size();
            for(int i=0;i<m;i+=8)
                chunks.push_back(table(level.pos,i,min(i+8,m),col));
            vector<XY> now;
            now.reserve(level.nodes.size());
            for(auto nd:level.nodes) {
                XY val=prev[nd.parent];
                U w=nd.word;
                for(auto& ch:chunks) {
                    val=add(val,ch[w%ch.size()]);
                    w/=ch.size();
                }
                now.push_back(val);
            }
            prev.swap(now);
        }
        vector<int> pos;
        for(int k=old+1;k<=r;k++)
            if(k%1171!=0) pos.push_back(k);
        int m=pos.size(),best=-1;
        U cost=numeric_limits<U>::max();
        for(int a=0;a<=m;a++) {
            if(m-a>14||a>17) continue;
            U queries=pw[a]*prev.size();
            if(queries>190000000) continue;
            U score=queries+2*pw[m-a];
            if(score<cost) {cost=score;best=a;}
        }
        if(best<0) { cout<<" COST-CUTOFF@"<<r<<endl; return; }
        int a=best,split=a+min(8,m-a);
        auto rl=table(pos,a,split,col),rh=table(pos,split,m,col);
        unsigned size=pw[m-a],nh=1;
        while(nh<size+size/3) nh*=2;
        vector<int> head(nh,-1),link(size);
        vector<unsigned> keys(size);
        each(rl,rh,[&](unsigned j,XY b){
            unsigned k=key(b),slot=mix(k)&(nh-1);
            keys[j]=k; link[j]=head[slot]; head[slot]=j;
        });
        auto ll=table(pos,0,min(a,8),col),lh=table(pos,min(a,8),a,col);
        vector<Node> newnodes;
        try {
            for(unsigned i=0;i<prev.size();i++) {
                XY pre=prev[i];
                each(ll,lh,[&](unsigned j,XY y){
                    unsigned k=key(neg(add(pre,y)));
                    for(int id=head[mix(k)&(nh-1)];id>=0;id=link[id]) {
                        if(keys[id]!=k) continue;
                        if(newnodes.size()>=6500000) throw 1;
                        newnodes.push_back({j+pw[a]*id,i});
                    }
                });
            }
        } catch(int) { cout<<" OUTPUT-CUTOFF@"<<r<<endl; return; }
        cout<<" "<<r<<":"<<newnodes.size()<<flush;
        if(newnodes.empty()) {cout<<" EXHAUSTED"<<endl;return;}
        levels.push_back({move(pos),move(newnodes)});
        old=r;
    }
    vector<cpp_int> B(h+1); B[0]=1;
    for(int k=0;k<h;k++) B[k+1]=-B[k]*(n-k)/(k+1);
    int exact=0;
    for(unsigned j=0;j<levels.back().nodes.size();j++) {
        vector<int> v(h+1); v[t]=1;
        unsigned ix=j;
        for(int l=(int)levels.size()-1;l>=0;l--) {
            auto nd=levels[l].nodes[ix]; U w=nd.word; ix=nd.parent;
            for(int k:levels[l].pos) {int d=w%3;w/=3;v[k]=(d==2?-1:d);}
        }
        cpp_int m0=0,m2=0;
        for(int k=t;k<=h;k++) if(v[k]) {
            cpp_int x=B[k]*v[k]; m0+=x; m2+=x*(n-2*k)*(n-2*k);
        }
        if(m0==0&&m2==0) {
            exact++;
            cout<<"\nEXACT EVEN a="; for(int x:v)cout<<"-0+"[x+1];cout<<endl;
        }
    }
    cout<<" exact="<<exact<<(exact?" EVEN-HIT":" EXHAUSTED")<<endl;
}
int main(int argc,char** argv) {
    pw[0]=1;for(int j=1;j<=33;j++)pw[j]=3*pw[j-1];
    solve(stoi(argv[1]));
}
"""
ranges = [(189,189),(205,210),(409,414),(787,788),(915,920),(1251,1256),
          (1677,1682),(2219,2220),(2419,2424),(2641,2642)]
# Try one representative of every outstanding strip before its neighbors.
ts = [s+d for d in range(6) for s,e in ranges if s+d<=e]
start = monotonic()
done, pending = [], []
with TemporaryDirectory() as tmp:
    f=Path(tmp)/"join.cpp"
    f.write_text(src)
    exe=str(Path(tmp)/"join")
    run(["g++","-std=c++17","-O3","-DNDEBUG",str(f),"-o",exe],check=True)
    for t in [159]+ts:
        secs=260-(monotonic()-start)
        if secs<2: break
        try:
            a=run([exe,str(t)],stdout=PIPE,stderr=PIPE,text=True,timeout=secs)
        except TimeoutExpired as e:
            print("TIME-CUTOFF",t,e.stdout,flush=True)
            break
        print(a.stdout.strip(),flush=True)
        if a.returncode:
            print("PROCESS CUTOFF",t,a.returncode,a.stderr[:200],flush=True)
            pending.append(t)
        elif t==159:
            assert "180:146" in a.stdout and a.stdout.rstrip().endswith("EXHAUSTED")
        elif a.stdout.rstrip().endswith("EXHAUSTED"):
            done.append(t)
        else:
            pending.append(t)
print("newly exhausted",sorted(done),"unresolved",sorted(set(ts)-set(done)),
      "seconds",round(monotonic()-start,2))
```
