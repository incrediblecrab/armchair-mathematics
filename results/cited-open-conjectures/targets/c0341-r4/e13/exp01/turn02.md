```python
import os, shutil, subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <queue>
#include <vector>
using namespace std;
using U=uint64_t;
const int N=42, W=10;
struct Bits {
    U w[W]={};
    void set(int i){w[i/64]|=1ULL<<(i%64);}
    void del(int i){w[i/64]&=~(1ULL<<(i%64));}
    bool has(int i)const{return w[i/64]>>(i%64)&1;}
};
struct Edge{int a,b,d;};
vector<Edge> E;
vector<Bits> masks,crosses;
vector<U> rimsets;
array<U,N> adj;
vector<int> sel,answer;
long long nodes,leaves,roots,done,singletons;
int words,L;
bool expired,found;
using Clock=chrono::steady_clock;
Clock::time_point deadline;

bool crossing(Edge e,Edge f){
    return (e.a<f.a && f.a<e.b && e.b<f.b) ||
           (f.a<e.a && e.a<f.b && f.b<e.b);
}
int dist(int a,int b){int x=abs(a-b);return min(x,42-x);}
void maskgen(int pos,int rem,U s){
    if(!rem){if(!((s&1)&&(s>>41&1)))rimsets.push_back(s);return;}
    for(int i=pos;i+2*(rem-1)<42;i++)maskgen(i+2,rem-1,s|(1ULL<<i));
}
void push(int j){
    auto [a,b,d]=E[j];sel.push_back(j);adj[a]|=1ULL<<b;adj[b]|=1ULL<<a;
}
void pop(){
    auto [a,b,d]=E[sel.back()];sel.pop_back();adj[a]^=1ULL<<b;adj[b]^=1ULL<<a;
}
bool dfs(Bits avail, const vector<int>& todo){
    ++nodes;
    if((nodes&4095)==0 && Clock::now()>deadline){expired=true;return false;}
    if(todo.empty()){answer=sel;return found=true;}
    // An unselected chord ab is legal exactly when the two length-five
    // neighborhoods are disjoint: otherwise it closes an odd walk <=11.
    array<U,N> r=adj,z;
    for(int h=2;h<=5;h++){
        for(int i=0;i<N;i++){
            U v=adj[i],u=0;
            while(v){int j=__builtin_ctzll(v);v&=v-1;u|=r[j];}
            z[i]=u;
        }
        r=z;
    }
    // A proposed chord may cross only one color class in each connected
    // component of the already selected chords' crossing graph.
    int n=sel.size();vector<int> col(n,-1);
    for(int i=0;i<n;i++)if(col[i]<0){
        Bits side[2];vector<int> q={i};col[i]=0;
        for(int k=0;k<(int)q.size();k++){
            int t=q[k],c=col[t];
            for(int w=0;w<words;w++)side[c].w[w]|=crosses[sel[t]].w[w];
            for(int j=0;j<n;j++)if(crosses[sel[t]].has(sel[j])){
                if(col[j]==c)abort();
                if(col[j]<0){col[j]=1-c;q.push_back(j);}
            }
        }
        if(q.size()>1)for(int w=0;w<words;w++)
            avail.w[w]&=~(side[0].w[w]&side[1].w[w]);
    }
    for(int w=0;w<words;w++){
        U v=avail.w[w];while(v){
            int b=__builtin_ctzll(v),j=64*w+b;v&=v-1;
            if(r[E[j].a]&r[E[j].b])avail.del(j);
        }
    }
    int best=-1,small=1000;
    for(int m:todo){
        int count=0;
        for(int w=0;w<words && count<small;w++)
            count+=__builtin_popcountll(masks[m].w[w]&avail.w[w]);
        if(count==0){++leaves;return false;}
        if(count<small){small=count;best=m;}
    }
    if(small==1)++singletons;
    // Partition completions by the first chosen available blocker of best.
    for(int w=0;w<words;w++){
        U v=avail.w[w]&masks[best].w[w];
        while(v){
            int b=__builtin_ctzll(v),j=64*w+b;v&=v-1;
            avail.del(j);
            vector<int> left;left.reserve(todo.size());
            for(int m:todo)if(!masks[m].has(j))left.push_back(m);
            push(j);bool ok=dfs(avail,left);pop();
            if(ok||expired)return ok;
        }
    }
    return false;
}
int main(int argc,char**argv){
    L=atoi(argv[1]);int seconds=atoi(argv[2]);
    int first=argc>3?atoi(argv[3]):0;
    int last=argc>4?atoi(argv[4]):1000;
    maskgen(0,20,0);
    if(rimsets.size()!=441)abort();
    int anchor=-1;
    for(int a=0;a<N;a++)for(int b=a+1;b<N;b++){
        int d=dist(a,b);if(d==1 || (!(d%2)&&d<L))continue;
        if(a==0&&b==L)anchor=E.size();
        E.push_back({a,b,d});
    }
    words=(E.size()+63)/64;if(words>W)abort();
    for(U s:rimsets){
        Bits m;
        for(int j=0;j<(int)E.size();j++)if((s>>E[j].a&1)&&(s>>E[j].b&1))m.set(j);
        masks.push_back(m);
    }
    for(auto e:E){
        Bits b;
        for(int j=0;j<(int)E.size();j++)if(crossing(e,E[j]))b.set(j);
        crosses.push_back(b);
    }
    for(int i=0;i<N;i++)adj[i]=(1ULL<<((i+1)%N))|(1ULL<<((i+41)%N));
    push(anchor);
    // A second anchor is a shortest odd-odd chord. Tie-break by the orbit
    // under the reflection i -> L-i of the first anchor; either member
    // of the first occupied orbit can be moved to its representative.
    auto key=[&](Edge e){
        int a=(42+L-e.a)%42,b=(42+L-e.b)%42;if(b<a)swap(a,b);
        return make_pair(e.d,min(make_pair(a,b),make_pair(e.a,e.b)));
    };
    vector<int> reps;
    for(int j=0;j<(int)E.size();j++){
        auto e=E[j];if((e.a&1)&&(e.b&1)&&key(e).second==make_pair(e.a,e.b))reps.push_back(j);
    }
    sort(reps.begin(),reps.end(),[&](int a,int b){return key(E[a])<key(E[b]);});
    roots=reps.size();deadline=Clock::now()+chrono::seconds(seconds);
    for(int t=first;t<min(last,(int)reps.size());t++){
        int j=reps[t];Bits avail;
        for(int h=0;h<(int)E.size();h++){
            if(h==j||h==anchor)continue;
            auto e=E[h];
            if((e.a&1)&&(e.b&1)&&key(e)<key(E[j]))continue;
            avail.set(h);
        }
        vector<int> todo;
        for(int m=0;m<441;m++)if(!masks[m].has(j)&&!masks[m].has(anchor))todo.push_back(m);
        // The two anchors alone are safe: an odd cycle must use exactly
        // one of these parity-preserving chords, whose span is >=12.
        push(j);dfs(avail,todo);pop();
        if(expired||found)break;
        done++;
    }
    printf("L=%d second-anchor-orbits=%lld tested-from=%d completed=%lld nodes=%lld dead-leaves=%lld forced=%lld %s\n",L,roots,first,done,nodes,leaves,singletons,
      found?"CANDIDATE":expired?"TIME LIMIT":"EXACT UNSAT FOR REQUESTED ORBITS");
    if(found){printf("CHORDS ");for(int j:answer)printf("(%d,%d) ",E[j].a,E[j].b);puts("");}
}
'''
with tempfile.TemporaryDirectory() as td:
    p = Path(td)
    (p/"search.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++")
    if cc is None:
        print("Native compiler unavailable")
    else:
        subprocess.run([cc,"-O3","-march=native","-std=c++17",str(p/"search.cpp"),"-o",str(p/"search")],check=True)
        for L,seconds in [(20,4),(18,15),(16,82),(14,82),(12,82)]:
            out=subprocess.check_output([str(p/"search"),str(L),str(seconds)],text=True)
            print(out,end="",flush=True)
            if "CANDIDATE" in out:
                break
```
