```python
from pathlib import Path
from tempfile import mkdtemp
from itertools import combinations
import hashlib, json, shutil, subprocess

work = Path(mkdtemp(prefix="marked-triangulations-"))
src = work / "enumerate.cpp"
src.write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <string>
#include <unordered_set>
using namespace std;

constexpr int V=17;
using B=unsigned char;
using Clock=chrono::steady_clock;
struct Rotation { B d[V]{}, r[V][V]{}; };
struct Model { int x[V]{}; }; // Four Boolean variables packed into each nibble.
const int expected[]={0,0,0,0,1,1,2,5,14,50,233,1249,7595,49566,339722,2406841};
int pc(int m){return __builtin_popcount((unsigned)m);}
int bit(int u){return 1<<u;}
int first(int m){return __builtin_ctz((unsigned)m);}
int pairmask[]={3,5,9,6,10,12}, allowed_last[16];

struct Orbits{
    int p[V];
    void clear(int n){for(int i=0;i<n;++i)p[i]=i;}
    int root(int i){return p[i]==i?i:p[i]=root(p[i]);}
    void join(int i,int j){i=root(i);j=root(j);p[max(i,j)]=min(i,j);}
};

string canonical(const Rotation& G,int n,Orbits& orb){
    int freq[V]{},pos[V][V];
    for(int u=0;u<n;++u){
        ++freq[G.d[u]];
        for(int i=0;i<G.d[u];++i)pos[u][G.r[u][i]]=i;
    }
    int rd=0;
    for(int k=3;k<n;++k)
        if(freq[k]&&(!rd||k*freq[k]<rd*freq[rd]))rd=k;
    int top=-1;
    struct Flag{int a,b,dir;};
    Flag flags[12*V]; int nf=0;
    for(int a=0;a<n;++a)if(G.d[a]==rd)
        for(int i=0;i<rd;++i)for(int s:{1,-1}){
            int b=G.r[a][i],w=G.r[a][(i+rd+s)%rd];
            int key=V*G.d[b]+G.d[w];
            if(key>top){top=key;nf=0;}
            if(key==top)flags[nf++]={a,b,s};
        }
    B best[7*V],ord0[V]; bool have=false;
    const int size=7*n-12;
    for(int f=0;f<nf;++f){
        auto [a,b,s]=flags[f];
        B code[7*V],ord[V],anchor[V],num[V];
        memset(num,255,n); num[a]=0;ord[0]=a;anchor[0]=b;
        int tail=1,len=0;
        for(int j=0;j<tail;++j){
            int u=ord[j],d=G.d[u],i=pos[u][anchor[j]];
            code[len++]=d;
            for(int t=0;t<d;++t){
                int w=G.r[u][i];
                if(num[w]==255){
                    num[w]=tail;ord[tail]=w;anchor[tail++]=u;
                }
                code[len++]=num[w];
                i+=s;if(i==d)i=0;else if(i<0)i=d-1;
            }
        }
        assert(tail==n&&len==size);
        int cmp=have?memcmp(code,best,len):-1;
        if(cmp<0){
            memcpy(best,code,len);memcpy(ord0,ord,n);orb.clear(n);have=true;
        }else if(cmp==0){
            for(int j=0;j<n;++j)orb.join(ord0[j],ord[j]);
        }
    }
    assert(have);
    return string((const char*)best,size);
}

Rotation decode(const string& code,int n){
    Rotation G;int k=0;
    for(int v=0;v<n;++v){
        G.d[v]=code[k++];
        memcpy(G.r[v],code.data()+k,G.d[v]);k+=G.d[v];
    }
    assert(k==(int)code.size());return G;
}

void validate(const Rotation& G,int n){
    int pos[V][V],m=0;
    for(int i=0;i<n;++i)fill(pos[i],pos[i]+n,-1);
    for(int v=0;v<n;++v){
        assert(G.d[v]>=3);m+=G.d[v];
        for(int j=0;j<G.d[v];++j){
            int u=G.r[v][j];assert(u<n&&u!=v&&pos[v][u]<0);
            pos[v][u]=j;
        }
    }
    assert(m==6*n-12);
    for(int v=0;v<n;++v)for(int j=0;j<G.d[v];++j){
        int u=G.r[v][j],w=G.r[v][(j+1)%G.d[v]];
        assert(pos[u][v]>=0&&pos[u][w]>=0);
        assert(G.r[u][(pos[u][w]+1)%G.d[u]]==v);
    }
}

template<class Emit>
void expand(const Rotation& G,int n,Emit emit){
    for(int d=3;d<=5;++d){
        int low=0,mind=n;
        for(int v=0;v<n;++v){
            mind=min(mind,(int)G.d[v]);if(G.d[v]<d)low|=bit(v);
        }
        if(mind<d-1||pc(low)>(d==3?3:2))continue;
        for(int a=0;a<n;++a){
            int da=G.d[a];
            if(da<d-1||da+4-d<d)continue;
            for(int i=0;i<da;++i){
                int P[5]={a},internal=0;
                for(int j=1;j<d;++j)P[j]=G.r[a][(i+j-1)%da];
                if(d==3&&a>min(P[1],P[2]))continue;
                if(d==4&&a>P[2])continue;
                if(low&~(bit(a)|bit(P[1])|bit(P[d-1])))continue;
                for(int j=2;j<d-1;++j)internal|=bit(P[j]);
                Rotation T=G;
                for(int j=0;j<d;++j){
                    int x=P[j],next=P[(j+1)%d],k=0;
                    for(int t=0;t<G.d[x];++t){
                        int w=G.r[x][t];
                        if((x==a&&(internal&bit(w)))||((internal&bit(x))&&w==a))
                            continue;
                        T.r[x][k++]=w;
                        if(w==next)T.r[x][k++]=n;
                    }
                    T.d[x]=k;T.r[n][j]=x;
                }
                T.d[n]=d;emit(T);
            }
        }
    }
}

// One-hot DPLL. For a neighborhood of size >=3, the six clauses
// each require some neighbor's selected bit to belong to one color pair.
// When only one vertex is unassigned, intersect all still-unhit pairs.
struct Search{
    int n,h,nb[V]{},neq[V]{},ord[V]{},pos[V]{},cnt[V]{},prev[V][V]{};
    int boards[4]{};Model model;
    Search(const Rotation& G,int n_,int h_):n(n_),h(h_){
        for(int v=0;v<n;++v)if(v!=h){
            for(int j=0;j<G.d[v];++j){
                int w=G.r[v][j];if(w!=h)nb[v]|=bit(w);
            }
            int q=nb[v],d=pc(q);
            // Degree two requires difference; degree three implies all
            // three pairwise differences. Use the latter for early pruning.
            if(d==2||d==3)for(int z=q;z;z&=z-1){
                int u=first(z);neq[u]|=q^bit(u);
            }
        }
        int used=0,rem=(bit(n)-1)^bit(h);
        for(int j=0;rem;++j){
            int best=-1,u=-1;
            for(int z=rem;z;z&=z-1){
                int w=first(z);
                int score=32*pc(neq[w]&used)+2*pc(neq[w])+G.d[w];
                if(score>best){best=score;u=w;}
            }
            ord[j]=u;pos[u]=j;used|=bit(u);rem^=bit(u);
        }
        for(int v=0;v<n;++v)if(pc(nb[v])>=3){
            int u=first(nb[v]);
            for(int z=nb[v];z;z&=z-1){
                int w=first(z);if(pos[w]>pos[u])u=w;
            }
            prev[u][cnt[u]++]=nb[v]^bit(u);
        }
    }
    int seen(int q) const{
        return (!!(boards[0]&q))|((!!(boards[1]&q))<<1)|
               ((!!(boards[2]&q))<<2)|((!!(boards[3]&q))<<3);
    }
    bool solve(int j){
        if(j==n-1)return true;
        int u=ord[j],avail=15^seen(neq[u]);
        for(int k=0;k<cnt[u]&&avail;++k)avail&=allowed_last[seen(prev[u][k])];
        for(;avail;avail&=avail-1){
            int c=first(avail);model.x[u]=bit(c);boards[c]|=bit(u);
            if(solve(j+1))return true;
            boards[c]^=bit(u);
        }
        return false;
    }
};

// Independent witness checker: reads the open neighborhoods from the
// rotation, without consulting the search clauses or variable ordering.
bool zero_deficit(const Rotation& G,int n,int h,const Model& M){
    for(int v=0;v<n;++v)if(v!=h){
        if(M.x[v]<=0||M.x[v]>8||pc(M.x[v])!=1)return false;
        int seen=0,d=0;
        for(int j=0;j<G.d[v];++j){
            int w=G.r[v][j];if(w!=h){seen|=M.x[w];++d;}
        }
        if(pc(seen)<min(d,3))return false;
    }
    return true;
}

long long hist[V],ncalls,reused,total=0;
void test(const Rotation& G,int n,Orbits& orb){
    validate(G,n);
    Model M;bool have=false;
    for(int h=0;h<n;++h)if(orb.root(h)==h){
        if(have&&zero_deficit(G,n,h,M))++reused;
        else{
            ++ncalls;Search S(G,n,h);
            if(!S.solve(0)){
                cout<<"REJECT "<<n<<" "<<h<<"\n";
                for(int v=0;v<n;++v){
                    for(int j=0;j<G.d[v];++j)cout<<(int)G.r[v][j]<<" ";
                    cout<<"\n";
                }
                cout.flush();exit(3);
            }
            M=S.model;
            assert(zero_deficit(G,n,h,M));
            M.x[h]=1;have=true; // Never counted in this disk.
        }
        ++hist[G.d[h]];++total;
    }
}

int main(int argc,char** argv){
    int limit=stoi(argv[1]);assert(limit>=4&&limit<=15);
    auto start=Clock::now();
    auto elapsed=[&](){return chrono::duration<double>(Clock::now()-start).count();};
    for(int s=0;s<16;++s){
        allowed_last[s]=15;
        for(int p:pairmask)if(!(s&p))allowed_last[s]&=p;
    }
    Rotation K;
    int rows[4][3]={{1,2,3},{2,0,3},{0,1,3},{0,2,1}};
    for(int v=0;v<4;++v){K.d[v]=3;copy(rows[v],rows[v]+3,K.r[v]);}
    unordered_set<string> layer;
    for(int n=4;n<=limit;++n){
        unordered_set<string> next;next.reserve(expected[n]);
        fill(hist,hist+V,0);ncalls=reused=0;
        auto accept=[&](const Rotation& G){
            Orbits o;auto key=canonical(G,n,o);
            if(next.insert(move(key)).second)test(G,n,o);
        };
        if(n==4)accept(K);
        else{
            int processed=0;
            for(const auto& key:layer){
                expand(decode(key,n-1),n-1,accept);
                if((++processed%128)==0&&elapsed()>265.0){
                    cout<<"PARTIAL disk order "<<n-1<<" unique spheres "<<next.size()
                        <<" verified disks "<<ncalls+reused<<endl;return 0;
                }
            }
        }
        assert((int)next.size()==expected[n]);
        cout<<"EXHAUSTED disk "<<n-1<<" spheres "<<next.size()<<" orbits "<<ncalls+reused
            <<" DPLL "<<ncalls<<" reused-and-checked "<<reused<<" cumulative "<<total
            <<" boundary";
        for(int i=3;i<n;++i)cout<<" "<<i<<":"<<hist[i];
        cout<<" seconds "<<elapsed()<<endl;
        layer.swap(next);
    }
}
''')
exe = work / "enumerate"
subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                str(src), "-o", str(exe)], check=True)
print("Generator:", src, "SHA256:", hashlib.sha256(src.read_bytes()).hexdigest(), flush=True)
p = subprocess.run([str(exe), "14"], stdout=subprocess.PIPE, text=True, timeout=278)
print(p.stdout, flush=True)
if p.returncode == 3:
    lines = p.stdout.splitlines()
    ix = next(i for i,s in enumerate(lines) if s.startswith("REJECT "))
    _, ns, hs = lines[ix].split()
    n, h = int(ns), int(hs)
    R = [list(map(int, s.split())) for s in lines[ix+1:ix+1+n]]
    keep = [u for u in range(n) if u != h]
    label = {u:i for i,u in enumerate(keep)}
    T = [[label[w] for w in R[v] if w != h] for v in keep]
    obj = {"rotation":T, "outer_cycle":[label[w] for w in R[h]], "adjacency":[sorted(t) for t in T]}
    (work/"disk.json").write_text(json.dumps(obj))
    print("Candidate:", obj, flush=True)
    from pysat.solvers import Glucose3
    k = len(T)
    X = lambda v,c: 1+c*k+v
    Y = lambda v,c: 1+4*k+c*k+v
    clauses = []
    for v,row in enumerate(obj["adjacency"]):
        xx = [X(v,c) for c in range(4)]
        clauses.append(xx)
        clauses.extend([-a,-b] for a,b in combinations(xx,2))
        yy = [Y(v,c) for c in range(4)]
        for c,y in enumerate(yy):
            nb = [X(w,c) for w in row]
            clauses.append([-y]+nb)
            clauses.extend([y,-x] for x in nb)
        clauses.extend(list(a) for a in combinations(yy,5-min(len(row),3)))
    with Glucose3(bootstrap_with=clauses, with_proof=True) as S:
        assert not S.solve(), "Native rejection contradicted by independent model"
        proof = list(S.get_proof() or [])
    if not proof or proof[-1].strip() != "0":
        proof.append("0")
    (work/"independent.cnf").write_text(f"p cnf {8*k} {len(clauses)}\n"+"".join(" ".join(map(str,c))+" 0\n" for c in clauses))
    (work/"refutation.drup").write_text("\n".join(proof)+"\n")
    def rup(clause):
        a = {-x for x in clause}
        if any(-x in a for x in a):
            return True
        while True:
            size = len(a)
            for q in clauses:
                if any(x in a for x in q):
                    continue
                left = [x for x in q if -x not in a]
                if not left:
                    return True
                if len(left)==1:
                    a.add(left[0])
            if len(a)==size:
                return False
    for s in proof:
        if s.startswith("d "):
            continue
        vals = list(map(int,s.split()))
        assert vals[-1]==0 and rup(vals[:-1]), s
        clauses.append(vals[:-1])
    assert clauses[-1]==[]
    print("CHECKED refutation:", len(proof), "lines;", work)
else:
    p.check_returncode()
```
