```python
import pathlib, shutil, subprocess, tempfile, time

source = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <memory>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;

constexpr int L=31;
using Vec=array<int64_t,3>;
struct Hash {
    size_t operator()(const Vec& p) const {
        uint64_t h=0;
        for(auto v:p) h=(h^uint64_t(v))*11995408973635179863ULL;
        return h^(h>>32);
    }
};
struct E {
    Vec p;
    int par=-1,s=-1,n=0,lm=0,rm=0,inv=0;
    array<int,3> l{-1,-1,-1},r{-1,-1,-1};
};
vector<E> G;
vector<int> off,down,own;
void ball() {
    // Coordinates are the three simple-coroot pairings of w*rho.
    const int A[3][3]={{2,-1,0},{-2,2,-3},{0,-1,2}};
    unordered_map<Vec,int,Hash> ids;
    G.push_back(E{Vec{1,1,1}}); ids[G[0].p]=0;
    for(int i=0;i<(int)G.size();++i) {
        Vec p=G[i].p;
        for(int s=0;s<3;++s) {
            assert(p[s]!=0);
            if(p[s]<0 || G[i].n==L) continue;
            Vec v=p;
            for(int j=0;j<3;++j) v[j]-=A[j][s]*p[s];
            auto h=ids.emplace(v,(int)G.size());
            int k=h.first->second;
            if(h.second) {
                E e{v}; e.par=i;e.s=s;e.n=G[i].n+1;G.push_back(e);
            }
            assert(G[k].n==G[i].n+1);
            G[i].l[s]=k;G[k].l[s]=i;
        }
    }
    off.resize(G.size()+1); own.assign(G.size(),-1);
    for(int i=0;i<(int)G.size();++i) {
        auto &e=G[i]; off[i]=down.size();
        if(!i) e.r=e.l;
        else {
            auto &p=G[e.par];
            for(int j=0;j<3;++j) {
                assert(p.r[j]>=0);
                e.r[j]=G[p.r[j]].l[e.s];
            }
            e.inv=G[p.inv].r[e.s]; assert(e.inv>=0);
            down.push_back(e.par);
            for(int k=off[e.par];k<off[e.par+1];++k) {
                int y=G[down[k]].l[e.s];
                assert(y>=0 && G[y].n<e.n); down.push_back(y);
            }
        }
        assert((int)down.size()-off[i]==e.n);
        for(int j=0;j<3;++j) {
            if(e.l[j]>=0 && G[e.l[j]].n<e.n) e.lm|=1<<j;
            if(e.r[j]>=0 && G[e.r[j]].n<e.n) e.rm|=1<<j;
        }
    }
    off.back()=down.size();
    for(int i=0;i<(int)G.size();++i) assert(G[G[i].inv].inv==i);
}
string word(int x) {
    string s;
    for(;x;x=G[x].par) s+=char('a'+G[x].s);
    return s;
}
int elem(const string& s) {
    int x=0;
    for(char c:s) {x=G[x].r[c-'a'];assert(x>=0);}
    return x;
}
struct Raw {vector<int> vertices,deg,up;vector<char> above;};
Raw expand(int w,int x) {
    // Independent of the block graph and of the recursive deletion table.
    Raw a; a.vertices={0}; a.deg.resize(G.size()); a.above.resize(G.size());
    vector<char> in(G.size());in[0]=1;
    for(char c:word(w)) {
        int n=a.vertices.size();
        for(int j=0;j<n;++j) {
            int v=G[a.vertices[j]].r[c-'a'];assert(v>=0);
            if(!in[v]) {in[v]=1;a.vertices.push_back(v);}
        }
    }
    assert(in[x]);sort(a.vertices.begin(),a.vertices.end());a.above[x]=1;
    vector<int> last(G.size(),-1);
    for(int y:a.vertices) {
        string u=word(y);
        for(int k=0;k<(int)u.size();++k) {
            int v=0;
            for(int j=0;j<(int)u.size();++j)
                if(j!=k) {v=G[v].r[u[j]-'a'];assert(v>=0);}
            assert(in[v] && G[v].n<G[y].n && last[v]!=y);
            last[v]=y;++a.deg[v];++a.deg[y];
            if(v==x) a.up.push_back(y);
            if(a.above[v]) a.above[y]=1;
        }
    }
    return a;
}
void certificate(int w,int x) {
    Raw a=expand(w,x);int z=-1;
    for(int y:a.vertices) if(a.above[y] && a.deg[y]>G[w].n) {z=y;break;}
    assert(z>=0 && a.deg[x]==G[w].n);
    for(int y:a.up) assert(a.deg[y]==G[w].n);
    cout<<"VERIFIED HIT J=empty w="<<word(w)<<" length="<<G[w].n
        <<" x="<<(x?word(x):"e")<<" degree="<<a.deg[x]
        <<" z="<<word(z)<<" degree="<<a.deg[z]<<" interval="<<a.vertices.size()<<endl;
    for(int y:a.up) cout<<"  upward "<<word(y)<<" degree="<<a.deg[y]<<'\n';
    cout<<flush;exit(0);
}
struct Stats {
    int64_t nt=0,pt=0,vt=0,blocks=0,vertices=0,pos=0,visible=0,one=0;
    int low=INT32_MAX,high=0;
    void add(const Stats& a) {
        nt+=a.nt;pt+=a.pt;vt+=a.vt;blocks+=a.blocks;vertices+=a.vertices;
        pos+=a.pos;visible+=a.visible;one+=a.one;
        low=min(low,a.low);high=max(high,a.high);
    }
    void show() const {
        cout<<" tops="<<nt<<" topsWithPositive="<<pt<<" topsWithDetectedZero="<<vt
            <<" blockTopPairs="<<blocks<<" vertexTopPairs="<<vertices
            <<" positivePairs="<<pos<<" zerosBelowPositive="<<visible
            <<" withOneDetector="<<one<<" detectorRange=";
        if(visible) cout<<low<<":"<<high;else cout<<"NA";
        cout<<" misses=0"<<endl;
    }
};
struct Node {int v=0,size=0,sumlen=0,begin=0,end=0;};
struct Edge {int c,wt;};
struct Acc {int up=0,det=0,reach=0;};
struct Graph {
    vector<Node> nodes;
    vector<Edge> edges;
    vector<Acc> acc;
    array<vector<int>,L+1> level;
    Graph(int lm,int rm) {
        int n=G.size();vector<int> mi(n),block(n,-1);
        for(int i=0;i<n;++i) {
            auto &e=G[i];int a=lm&e.lm,b=rm&e.rm;
            mi[i]=a?mi[e.l[__builtin_ctz(a)]]:
                  b?mi[e.r[__builtin_ctz(b)]]:i;
            if(a==lm && b==rm) {
                assert(block[mi[i]]==-1);
                int d=nodes.size();
                block[mi[i]]=d;nodes.push_back(Node{i});
                if(e.lm==lm && e.rm==rm) own[i]=d;
            }
        }
        for(int i=0;i<n;++i) {
            int b=block[mi[i]];
            if(b>=0) {++nodes[b].size;nodes[b].sumlen+=G[i].n;}
        }
        vector<int> mult(nodes.size());
        for(int d=0;d<(int)nodes.size();++d) {
            Node &D=nodes[d];int seen[L+1],nseen=0;
            D.begin=edges.size();
            for(int j=off[D.v];j<off[D.v+1];++j) {
                int c=block[mi[down[j]]];assert(c>=0);
                if(c!=d) {
                    assert(G[nodes[c].v].n<G[D.v].n);
                    if(!mult[c]++) seen[nseen++]=c;
                }
            }
            for(int j=0;j<nseen;++j) {
                int c=seen[j],num=D.size*mult[c];
                assert(num%nodes[c].size==0);
                edges.push_back({c,num/nodes[c].size});mult[c]=0;
            }
            D.end=edges.size();
        }
        acc.resize(nodes.size());
    }
    Stats test(int w,const Raw* raw=nullptr) {
        Stats st;st.nt=1;int h=G[w].n;int64_t checksum=0;
        assert(own[w]>=0 && nodes[own[w]].v==w);
        level[h].push_back(own[w]);
        for(int l=h;l>=0;--l) {
            for(int d:level[l]) {
                const auto &D=nodes[d];Acc f=acc[d];acc[d]={};
                int q=f.up+l-h;assert(q>=0);
                if(raw) assert(raw->deg[D.v]==q+h);
                checksum+=int64_t(D.size)*(q+h)-2*D.sumlen;
                ++st.blocks;st.vertices+=D.size;
                if(q) st.pos+=D.size;
                else if(f.reach) {
                    if(!f.det) certificate(w,D.v);
                    st.visible+=D.size;st.one+=(f.det==1)*D.size;
                    st.low=min(st.low,f.det);st.high=max(st.high,f.det);
                }
                int has=(q!=0)||f.reach;
                for(int j=D.begin;j<D.end;++j) {
                    Edge e=edges[j];Acc &a=acc[e.c];
                    if(!a.up) level[G[nodes[e.c].v].n].push_back(e.c);
                    a.up+=e.wt;a.det+=(q!=0)*e.wt;a.reach|=has;
                }
            }
            level[l].clear();
        }
        assert(checksum==0);
        st.pt=st.pos!=0;st.vt=st.visible!=0;
        if(raw) {
            int p=0;for(int y:raw->vertices) p+=raw->deg[y]>h;
            assert(st.vertices==(int)raw->vertices.size() && st.pos==p);
        }
        return st;
    }
};
unique_ptr<Graph> graphs[8][8];
vector<Stats> memo;
Stats run(int w,const Raw* raw=nullptr) {
    if(!raw && memo[w].nt) return memo[w];
    int i=G[w].inv;
    if(!raw && (G[i].lm<G[w].lm || (G[i].lm==G[w].lm && i<w))) w=i;
    auto &g=graphs[G[w].lm][G[w].rm];
    if(!g) g=make_unique<Graph>(G[w].lm,G[w].rm);
    Stats a=g->test(w,raw);memo[w]=memo[G[w].inv]=a;return a;
}
int main(int argc,char** argv) {
    int lo=argc>1?atoi(argv[1]):0,hi=argc>2?atoi(argv[2]):L;
    ball();memo.resize(G.size());
    int w=elem("abcbcbacbacbcbacbcbacbacbcbacb"),x=elem("bcbabcbacbcbabcba");
    int z=elem("acbacbabcbacbacbabcbacb");
    Raw a=expand(w,x);
    assert(G[w].n==30 && G[x].n==17 && a.vertices.size()==11520);
    assert(a.above[z] && a.deg[z]==31 && a.deg[x]==30 && a.up.size()==13);
    vector<int> detectors;
    for(int y:a.up) {
        assert(a.deg[y]>=30);
        if(a.deg[y]>30) detectors.push_back(y);
    }
    vector<int> expected={elem("bcbabcbacbacbabcba"),elem("bcbabcbacbcbacbcba")};
    sort(expected.begin(),expected.end());
    assert(detectors==expected && a.deg[expected[0]]==31 && a.deg[expected[1]]==31);
    cout<<"CONTROL |I|="<<a.vertices.size()<<" d(x)="<<a.deg[x]<<" d(z)="<<a.deg[z]
        <<" upward=13 degrees={30:11,31:2} detectors=bcbabcbacbacbabcba,bcbabcbacbcbacbcba"<<endl;
    Stats control=run(w,&a);cout<<"CONTROL all sources";control.show();
    if(argc<=3 || atoi(argv[3])) {
        Stats s;
        for(int u:a.vertices) if(u!=w) s.add(run(u));
        cout<<"ALL PROPER SUBTOPS";s.show();
    }
    Stats total;
    for(int n=lo;n<=hi;++n) {
        Stats s;
        for(int i=0;i<(int)G.size();++i) if(G[i].n==n) s.add(run(i));
        total.add(s);cout<<"EXHAUSTED length="<<n;s.show();
        if(n==14 && !lo) {cout<<"CUMULATIVE through 14";total.show();}
    }
    cout<<"SWEEP TOTAL lengths "<<lo<<".."<<hi;total.show();
}
'''
cc = next((p for n in ("c++", "g++", "clang++") if (p := shutil.which(n))), None)
if cc is None:
    print("No native C++ compiler found; use the NumPy/SciPy implementation next.")
else:
    start = time.monotonic()
    work = pathlib.Path(tempfile.mkdtemp(prefix="lookup462-"))
    src, exe = work / "scan.cpp", work / "scan"
    src.write_text(source)
    c = subprocess.run([cc, "-O3", "-std=c++17", str(src), "-o", str(exe)],
                       capture_output=True, text=True)
    if c.returncode:
        print(c.stderr)
    else:
        try:
            r = subprocess.run([str(exe), "0", "31", "1"], stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, text=True,
                               timeout=max(1, 282 - (time.monotonic() - start)))
            print(r.stdout, end="")
            print("exit", r.returncode, "elapsed seconds", round(time.monotonic()-start, 2))
        except subprocess.TimeoutExpired as e:
            print((e.stdout or b"").decode(), end="")
            print("Time slice ended. Resume executable:", exe,
                  "arguments: FIRST_UNFINISHED_LENGTH 31 0")
        else:
            exe.unlink()
    src.unlink()
    if not exe.exists():
        work.rmdir()
```
