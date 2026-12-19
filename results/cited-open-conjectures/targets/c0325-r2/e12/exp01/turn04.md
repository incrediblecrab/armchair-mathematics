```python
# Independent rerun: use b <= C(6,2) = 15, not Langer's bound.
# Identify red seeds only by axis reflections and relabeling, not by changing
# sweep direction. Check the insertion routine against two exact real fixtures.
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import tempfile, shutil, subprocess

def wiring(lines):
    order = sorted(range(len(lines)), key=lambda i: (-lines[i][0], lines[i][1]))
    dirs, rows = [], []
    for i in order:
        if not dirs or lines[dirs[-1][0]][0] != lines[i][0]:
            dirs.append([])
        dirs[-1].append(i)
    for i, (m, c) in enumerate(lines):
        at = {}
        for j, (n, d) in enumerate(lines):
            if n != m:
                x = F(d-c, m-n)
                at[x] = at.get(x, 1 << i) | (1 << j)
        rows.append([at[x] for x in sorted(at)])
    return [dirs, rows]

def controls(lines):
    states = [wiring(lines[:i]) for i in range(1, len(lines)+1)]
    dirs, rows = states[-1]
    assert all(not (min(d) < 6 <= max(d)) for d in dirs)
    flats = set(sum(rows, []))
    assert all(min((v & 63).bit_count(), (v >> 6).bit_count()) == 1 for v in flats)
    unsafe = [sum(any(((v >> 6) if i < 6 else (v & 63)).bit_count() >= 2
                      for v in rows[i]) for i in group)
              for group in (range(6), range(6,len(lines)))]
    print("real control: reds, blues, unsafe reds, unsafe blues:",
          6, len(lines)-6, *unsafe, flush=True)
    return states

# x'=x+3y. Reds x=2,1,0,-1,-2 and y=0. Blues y=2x and y=x-i.
control1 = controls([(F(1,3), F(-i,3)) for i in (2,1,0,-1,-2)] + [(0,0)]
                    + [(F(2,7),0)] + [(F(1,4), F(-i,4)) for i in (1,-1,2,-2)])
# Fifteen parallel blues, one through each simple red crossing.
red = [(i,-i*i) for i in reversed(range(6))]
control2 = controls(red + [(101,i*j-101*(i+j)) for (i,_),(j,_) in combinations(red,2)])
def literal(x):
    return str(x) if isinstance(x,int) else "{"+",".join(map(literal,x))+"}"

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
using V=vector<int>;
using Rows=vector<V>;
struct A{Rows d,o;};
struct Edge{int flip,slot;};
using Graph=unordered_map<int,vector<Edge>>;
int pop(int x){return __builtin_popcount((unsigned)x);}
int idx(int x){return __builtin_ctz((unsigned)x);}
int bits(const V& v){int x=0;for(int y:v)x|=1<<y;return x;}

Graph cells(const A& a,bool blue){
    Graph G;
    int lower=0;
    for(const V& group:a.d)for(int i:group){
        int u=1<<i, s=lower;lower|=u;
        auto& row=a.o[i];
        for(int j=0;;++j){
            if(!blue || i<6){
                G[s].push_back({u,j});G[s^u].push_back({u,j});
            }
            if(j==(int)row.size())break;
            int v=row[j], t=s^v^u;
            // Each chamber incident with v can cross v into its opposite.
            if(!blue || !(v>>6) || pop(v&63)==1){
                for(int face:{s,s^u,t,t^u}){
                    auto& z=G[face];
                    if(none_of(z.begin(),z.end(),[&](Edge e){return e.flip==v;}))
                        z.push_back({v,-1});
                }
            }
            s=t;
        }
    }
    return G;
}

template<class Emit> void insertions(const A& a,const Graph& G,int dir,int slot,
                                     int anchor,Emit emit){
    bool parallel=slot>=0;
    int n=a.o.size(),u=1<<n,s0=0,s1=0;
    for(int i=0;i<dir;++i)s0|=bits(a.d[i]);
    for(int i=dir+(int)parallel;i<(int)a.d.size();++i)s1|=bits(a.d[i]);
    if(parallel)for(int j=0;j<slot;++j){
        int t=1<<a.d[dir][j];s0|=t;s1|=t;
    }
    if(anchor&~(s0^s1))return;
    array<Edge,24> path;
    auto rec=[&](auto&& self,int s,int required,int len)->void{
        if(s==s1){
            if(required)return;
            A z=a;z.o.emplace_back();
            if(parallel)z.d[dir].insert(z.d[dir].begin()+slot,n);
            else z.d.insert(z.d.begin()+dir,V{n});
            for(int j=0;j<len;++j){
                auto [f,k]=path[j];
                z.o[n].push_back(f|u);
                if(k>=0){
                    auto& r=z.o[idx(f)];r.insert(r.begin()+k,f|u);
                }else for(int w=f;w;w&=w-1){
                    auto& r=z.o[idx(w)];auto p=find(r.begin(),r.end(),f);
                    assert(p!=r.end());*p|=u;
                }
            }
            emit(z);return;
        }
        auto p=G.find(s);if(p==G.end())return;
        for(auto e:p->second){
            if(e.flip&~(s^s1))continue;
            if((e.flip&required) && e.flip!=required)continue;
            path[len]=e;
            self(self,s^e.flip,e.flip==required?0:required,len+1);
        }
    };
    rec(rec,s0,anchor,0);
}

void fixture(const vector<A>& states){
    for(int n=1;n<(int)states.size();++n){
        const A& a=states[n-1];const A& t=states[n];
        int dir=0;
        while(find(t.d[dir].begin(),t.d[dir].end(),n)==t.d[dir].end())++dir;
        int slot=t.d[dir].size()==1?-1:
            find(t.d[dir].begin(),t.d[dir].end(),n)-t.d[dir].begin();
        int anchor=0;
        if(n>=6){
            for(int v:t.o[n])if(pop(v&63)>=2){anchor=v&63;break;}
            assert(anchor);
        }else assert(dir==(int)a.d.size()-(slot>=0));
        int matches=0;
        insertions(a,cells(a,n>=6),dir,slot,anchor,[&](const A& z){
            matches+=(z.d==t.d && z.o==t.o);
        });
        assert(matches==1);
    }
    cout<<"recovered all "<<states.size()-1<<" exact control extensions uniquely"<<endl;
}

V reflection_key(const A& a){
    V best;
    for(int rx:{0,1})for(int ry:{0,1}){
        Rows d=a.d;
        if(rx!=ry)reverse(d.begin(),d.end());
        if(ry)for(auto& group:d)reverse(group.begin(),group.end());
        V key;int bit=1;
        array<int,6> perm{};
        for(auto& group:d){
            key.push_back(group.size());
            for(int i:group){perm[i]=bit;bit*=2;}
        }
        key.push_back(0);
        for(auto& group:d)for(int i:group){
            auto& row=a.o[i];
            for(int j=0;j<(int)row.size();++j){
                int f=row[rx?row.size()-1-j:j],v=0;
                for(int w=f;w;w&=w-1)v|=perm[idx(w)];
                key.push_back(v);
            }
            key.push_back(0);
        }
        if(best.empty()||key<best)best=move(key);
    }
    return best;
}
map<V,A> seeds;int raw=0,eligible=0;
void reds(const A& a){
    if(a.o.size()==6){
        ++raw;set<int> v;
        for(auto& row:a.o)v.insert(row.begin(),row.end());
        if(v.size()>=6){++eligible;seeds.emplace(reflection_key(a),a);}
        return;
    }
    auto G=cells(a,false);
    int k=a.d.size();
    insertions(a,G,k,-1,0,reds);
    insertions(a,G,k-1,a.d.back().size(),0,reds);
}
using Counts=array<long long,16>;
Counts visits{},term{},survive{};
void blues(const A& a){
    int b=a.o.size()-6;
    ++visits[b];
    uint64_t missing=0;int unsafe=0;
    array<int,6> left{},free{};
    for(int r=0;r<6;++r)for(int v:a.o[r]){
        if(!(v>>6)){missing|=uint64_t(1)<<v;++left[r];}
        else if(pop(v&63)==1){
            free[r]+=pop(v>>6);
            if(pop(v>>6)>=2)unsafe|=1<<r;
        }
    }
    if(!missing){
        if(b>=6){++term[b];if(unsafe==63)++survive[b];}
        return;
    }
    int outstanding=__builtin_popcountll(missing);
    // Each remaining blue must cover at least one currently missing vertex.
    if(b+outstanding<6)return;
    for(int r=0;r<6;++r)if(!(unsafe&(1<<r))){
        if(free[r]+outstanding-left[r]<2)return;
    }
    int anchor=0;
    for(uint64_t f=missing;f;f&=f-1){
        int v=__builtin_ctzll(f);
        if(pop(v)>pop(anchor))anchor=v;
    }
    auto G=cells(a,true);
    int k=a.d.size();
    for(int d=0;d<=k;++d){
        insertions(a,G,d,-1,anchor,blues);
        // Any counterexample has an outside blue for a parallel class.
        // Its own red-red vertex leaves only four distinct witness reds
        // for its crossings with the members of that class.
        if(d<k && a.d[d][0]>=6 && a.d[d].size()<4)
            for(int s=0;s<=(int)a.d[d].size();++s)insertions(a,G,d,s,anchor,blues);
    }
}
int main(){
    fixture(FIX1);fixture(FIX2);
    reds({{{0}},{{}}});
    cout<<"red marked types "<<raw<<", eligible "<<eligible
        <<", axis-reflection representatives "<<seeds.size()<<endl;
    int done=0;auto start=chrono::steady_clock::now();
    for(auto& kv:seeds){
        blues(kv.second);
        if(++done%1000==0)cout<<"seeds finished "<<done<<", seconds "
            <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
    }
    cout<<"seeds finished "<<done<<endl;
    for(auto c:{visits,term,survive}){
        for(auto x:c)cout<<x<<" ";cout<<endl;
    }
}
'''
src = src.replace("FIX1", literal(control1)).replace("FIX2", literal(control2))
with tempfile.TemporaryDirectory() as d:
    p = Path(d)/"check.cpp"
    p.write_text(src)
    exe = str(Path(d)/"check")
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3",str(p),"-o",exe],check=True)
    subprocess.run([exe],check=True)
```
