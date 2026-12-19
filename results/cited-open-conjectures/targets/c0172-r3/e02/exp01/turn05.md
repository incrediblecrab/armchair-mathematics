```python
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import combinations
import base64, hashlib, json, shutil, subprocess, zlib

source = r'''
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstring>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;
using B=unsigned char;
constexpr int N=18;
int bit(int x){return 1<<x;}
int first(int x){return __builtin_ctz((unsigned)x);}
int pop(int x){return __builtin_popcount((unsigned)x);}
struct G{B d[N]{},r[N][N]{};int nb[N]{};};
struct Orb{
    int p[N];
    void init(int n){for(int i=0;i<n;++i)p[i]=i;}
    int root(int i){return p[i]==i?i:p[i]=root(p[i]);}
    void join(int i,int j){i=root(i);j=root(j);p[max(i,j)]=min(i,j);}
};
struct Flag{int v,i,s;bool undo;};

// A flag specifies a minimum-degree deletion, a legal fan apex for
// filling its hole, and an orientation. Select maximal neighbor-degree
// word, then minimal rooted rotation code. All ties are automorphic.
bool canon(const G& g,int n,bool child,string& key,Orb& o){
    int d=*min_element(g.d,g.d+n),top=-1,nf=0;
    assert(d>=3&&d<=5);
    Flag flags[12*N];
    for(int v=n-1;v>=0;--v)if(g.d[v]==d){
        for(int i=0;i<d;++i){
            int a=g.r[v][i];bool legal=true;
            for(int j=2;j<=d-2;++j)if(g.nb[a]&bit(g.r[v][(i+j)%d]))legal=false;
            if(!legal)continue;
            bool undo=v==n-1&&(d==3||i==0||(d==4&&i==2));
            for(int s:{1,-1}){
                int k=i,word=0;
                for(int j=0;j<d;++j){
                    word=(word<<5)+g.d[g.r[v][k]];
                    k+=s;if(k==d)k=0;else if(k<0)k=d-1;
                }
                if(word>top){
                    if(child&&v!=n-1)return false;
                    top=word;nf=0;
                }
                if(word==top)flags[nf++]={v,i,s,undo};
            }
        }
        if(child&&v==n-1){
            bool can=false;
            for(int f=0;f<nf;++f)can|=flags[f].undo;
            if(!can)return false;
        }
    }
    assert(nf);
    B best[7*N],base[N];bool have=false,accepted=false;
    for(int f=0;f<nf;++f){
        auto [v,i,s,undo]=flags[f];
        B num[N],order[N],anchor[N],code[7*N];
        memset(num,255,n);num[v]=0;order[0]=v;anchor[0]=g.r[v][i];
        int tail=1,len=0;
        for(int t=0;t<tail;++t){
            int x=order[t],dx=g.d[x],j=0;
            while(g.r[x][j]!=anchor[t])++j;
            code[len++]=dx;
            for(int l=0;l<dx;++l){
                int w=g.r[x][j];
                if(num[w]==255){
                    num[w]=tail;order[tail]=w;anchor[tail++]=x;
                }
                code[len++]=num[w];j+=s;
                if(j==dx)j=0;else if(j<0)j=dx-1;
            }
        }
        assert(tail==n&&len==7*n-12);
        int cmp=have?memcmp(code,best,len):-1;
        if(cmp<0){
            memcpy(best,code,len);memcpy(base,order,n);o.init(n);
            accepted=undo;have=true;
        }else if(cmp==0){
            accepted|=undo;
            for(int j=0;j<n;++j)o.join(order[j],base[j]);
        }
    }
    if(child&&!accepted)return false;
    key.assign((char*)best,7*n-12);return true;
}
G decode(const string& code,int n){
    G g;int k=0;
    for(int v=0;v<n;++v){
        g.d[v]=code[k++];
        for(int j=0;j<g.d[v];++j){
            int w=code[k++];g.r[v][j]=w;g.nb[v]|=bit(w);
        }
    }
    assert(k==(int)code.size());return g;
}

template<class Emit> void children(const G& g,int n,Emit emit){
    set<string> siblings;
    int md=*min_element(g.d,g.d+n);
    for(int d=3;d<=min(5,md+1);++d){
        int low=0;
        for(int x=0;x<n;++x)if(g.d[x]<d)low|=bit(x);
        if(pop(low)>(d==3?3:2))continue;
        for(int a=0;a<n;++a){
            int da=g.d[a];if(da<d-1||da+4-d<d)continue;
            for(int i=0;i<da;++i){
                int p[5]={a},internal=0;
                for(int j=1;j<d;++j)p[j]=g.r[a][(i+j-1)%da];
                if(d==3&&a>min(p[1],p[2]))continue;
                if(d==4&&a>p[2])continue;
                if(low&~(bit(a)|bit(p[1])|bit(p[d-1])))continue;
                for(int j=2;j<d-1;++j)internal|=bit(p[j]);
                G t=g;
                for(int j=0;j<d;++j){
                    int x=p[j],k=0,next=p[(j+1)%d];
                    int remove=x==a?internal:((internal&bit(x))?bit(a):0);
                    t.nb[x]=(g.nb[x]&~remove)|bit(n);
                    for(int l=0;l<g.d[x];++l){
                        int w=g.r[x][l];if(remove&bit(w))continue;
                        t.r[x][k++]=w;if(w==next)t.r[x][k++]=n;
                    }
                    t.d[x]=k;t.r[n][j]=x;t.nb[n]|=bit(x);
                }
                t.d[n]=d;
                string key;Orb o;
                if(canon(t,n+1,true,key,o)&&siblings.insert(key).second)emit(t,key,o);
            }
        }
    }
}

int lastok[16];
struct Model{int val[N]{};};
struct SAT{
    int ord[N],last[N][N],count[N]{},neq[N]{},board[4]{},n;
    Model m;
    SAT(const G& g,int size,int h):n(size-1){
        int pos[N]{},nb[N]{};
        for(int v=0;v<size;++v)if(v!=h){
            int q=nb[v]=g.nb[v]&~bit(h),k=pop(q);
            if(k==2||k==3)for(int z=q;z;z&=z-1){
                int u=first(z);neq[u]|=q^bit(u);
            }
        }
        int used=0,rem=(bit(size)-1)^bit(h);
        for(int j=0;j<n;++j){
            int best=-1,u=-1;
            for(int z=rem;z;z&=z-1){
                int w=first(z);
                int score=32*pop(neq[w]&used)+2*pop(neq[w])+g.d[w];
                if(score>best){best=score;u=w;}
            }
            ord[j]=u;pos[u]=j;used|=bit(u);rem^=bit(u);
        }
        for(int v=0;v<size;++v)if(pop(nb[v])>=3){
            int u=first(nb[v]);
            for(int z=nb[v];z;z&=z-1){
                int w=first(z);if(pos[w]>pos[u])u=w;
            }
            last[u][count[u]++]=nb[v]^bit(u);
        }
    }
    int seen(int q) const{
        return (!!(board[0]&q))|((!!(board[1]&q))<<1)|
            ((!!(board[2]&q))<<2)|((!!(board[3]&q))<<3);
    }
    bool solve(int j){
        if(j==n)return true;
        int u=ord[j],av=15^seen(neq[u]);
        for(int i=0;i<count[u]&&av;++i)av&=lastok[seen(last[u][i])];
        for(;av;av&=av-1){
            int c=first(av);m.val[u]=bit(c);board[c]|=bit(u);
            if(solve(j+1))return true;
            board[c]^=bit(u);
        }
        return false;
    }
};
bool witness(const G& g,int n,int h,const Model& m){
    for(int v=0;v<n;++v)if(v!=h){
        if(m.val[v]<1||m.val[v]>8||pop(m.val[v])!=1)return false;
        int seen=0,d=0;
        for(int j=0;j<g.d[v];++j){
            int w=g.r[v][j];if(w!=h){seen|=m.val[w];++d;}
        }
        if(pop(seen)<min(d,3))return false;
    }
    return true;
}
long long hist[N]{},layers[N]{},calls=0,reuses=0;
void test(const G& g,int n,Orb& o){
    int edges=0;
    for(int v=0;v<n;++v){
        int row=0;edges+=g.d[v];
        for(int j=0;j<g.d[v];++j){
            int u=g.r[v][j],w=g.r[v][(j+1)%g.d[v]];
            assert(u<n&&u!=v&&!(row&bit(u)));row|=bit(u);
            const B* f=find(g.r[u],g.r[u]+g.d[u],w);
            assert(f!=g.r[u]+g.d[u]&&g.r[u][(f-g.r[u]+1)%g.d[u]]==v);
        }
        assert(row==g.nb[v]);
    }
    assert(edges==6*n-12);
    Model m;bool have=false;
    for(int h=0;h<n;++h)if(o.root(h)==h){
        if(have&&witness(g,n,h,m))++reuses;
        else{
            ++calls;SAT s(g,n,h);
            if(!s.solve(0)){
                cout<<"REJECT "<<n<<" "<<h<<"\n";
                for(int v=0;v<n;++v){
                    for(int j=0;j<g.d[v];++j)cout<<(int)g.r[v][j]<<" ";
                    cout<<"\n";
                }
                cout.flush();exit(3);
            }
            m=s.m;assert(witness(g,n,h,m));have=true;
            m.val[h]=1;
        }
        ++hist[g.d[h]];
    }
}
int target;
void visit(const G& g,int n,Orb& o){
    ++layers[n];
    if(n==target){test(g,n,o);return;}
    children(g,n,[&](const G& t,const string&,Orb& a){visit(t,n+1,a);});
}
int main(int argc,char** argv){
    assert(argc==4);
    target=stoi(argv[1]);int lo=stoi(argv[2]),seconds=stoi(argv[3]);
    assert(target>=11&&target<N);
    for(int s=0;s<16;++s){
        lastok[s]=15;
        for(int p:{3,5,9,6,10,12})if(!(p&s))lastok[s]&=p;
    }
    int rr[][3]={{1,2,3},{2,0,3},{0,1,3},{0,2,1}};
    G k;
    for(int i=0;i<4;++i){
        k.d[i]=3;copy(rr[i],rr[i]+3,k.r[i]);k.nb[i]=15^bit(i);
    }
    Orb o;string key;assert(canon(k,4,false,key,o));
    set<string> layer{key};
    const int counts[]={1,1,2,5,14,50,233,1249};
    for(int n=4;n<11;++n){
        set<string> next;
        for(auto& c:layer)children(decode(c,n),n,[&](const G&,const string& s,Orb&){
            assert(next.insert(s).second);
        });
        assert((int)next.size()==counts[n-3]);layer.swap(next);
    }
    using clock=chrono::steady_clock;
    auto start=clock::now();
    int index=0,hi=lo;
    for(auto& c:layer){
        if(index++<lo)continue;
        auto g=decode(c,11);Orb dummy;
        if(target==11){string s;assert(canon(g,11,false,s,dummy));}
        visit(g,11,dummy);hi=index;
        if((clock::now()-start)>=chrono::seconds(seconds))break;
    }
    cout<<"sphere "<<target<<" seeds ["<<lo<<","<<hi<<")/1249 layers_from_11";
    for(int n=11;n<=target;++n)cout<<" "<<layers[n];
    cout<<" orbit_disks "<<calls+reuses<<" searched "<<calls<<" reused_checked "<<reuses
        <<" boundary_from_3";
    for(int j=3;j<target;++j)cout<<" "<<hist[j];
    cout<<" sec "<<chrono::duration<double>(clock::now()-start).count()<<endl;
    if(lo==0&&hi==1249){
        const long long expected[]={1249,7595,49566,339722,2406841,17490241,129664753};
        for(int n=11;n<=target;++n)assert(layers[n]==expected[n-11]);
        if(target==14)assert(calls+reuses==4717745);
    }
}
'''
assert hashlib.sha256(source.encode()).hexdigest() == "8cab4a6111c964f7c8e62429c5f45abb1ea3a89b9da74b117028e55574fbf616"

def certify(lines):
    from pysat.solvers import Glucose3
    _, n, h = lines[0].split()
    n, h = int(n), int(h)
    R = [list(map(int, row.split())) for row in lines[1:]]
    keep = [v for v in range(n) if v != h]
    T = [[keep.index(w) for w in R[v] if w != h] for v in keep]
    obj = {"rotation":T, "adjacency":[sorted(row) for row in T],
           "outer_cycle":[keep.index(w) for w in R[h]]}
    print("CANDIDATE", json.dumps(obj), flush=True)
    k = len(T)
    X = lambda v,c: 1+k*c+v
    Y = lambda v,c: 1+k*(4+c)+v
    F = []
    for v,row in enumerate(obj["adjacency"]):
        xx = [X(v,c) for c in range(4)]
        F.append(xx)
        F.extend([-a,-b] for a,b in combinations(xx,2))
        yy = [Y(v,c) for c in range(4)]
        for c,y in enumerate(yy):
            nb = [X(w,c) for w in row]
            F.append([-y]+nb)
            F.extend([y,-x] for x in nb)
        F.extend(list(q) for q in combinations(yy,5-min(len(row),3)))
    dimacs = f"p cnf {8*k} {len(F)}\n"+"".join(" ".join(map(str,q))+" 0\n" for q in F)
    with Glucose3(bootstrap_with=F, with_proof=True) as S:
        assert not S.solve(), "Independent encoding found a coloring"
        proof = list(S.get_proof() or [])
    if not proof or proof[-1].strip() != "0":
        proof.append("0")
    def rup(clause):
        a = {-x for x in clause}
        if any(-x in a for x in a):
            return True
        while True:
            size = len(a)
            for q in F:
                if any(x in a for x in q):
                    continue
                left = [x for x in q if -x not in a]
                if not left:
                    return True
                if len(left)==1:
                    a.add(left[0])
            if len(a)==size:
                return False
    for line in proof:
        if line.startswith("d "):
            continue
        vals = list(map(int,line.split()))
        assert vals[-1]==0 and rup(vals[:-1]), line
        F.append(vals[:-1])
    assert F[-1]==[]
    bundle = json.dumps({"disk":obj,"dimacs":dimacs,"drup":"\n".join(proof)+"\n"}).encode()
    print("CHECKED proof bundle (zlib/base64)", base64.b64encode(zlib.compress(bundle,9)).decode())

with TemporaryDirectory(prefix="marked-disks-") as tmp:
    path = Path(tmp)
    (path/"tree.cpp").write_text(source)
    exe = path/"tree"
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    str(path/"tree.cpp"), "-o", str(exe)], check=True)
    p = subprocess.run([str(exe),"16","498","275"], capture_output=True, text=True, timeout=288)
    print(p.stdout, p.stderr, flush=True)
    if p.returncode==3:
        certify(p.stdout.splitlines())
    else:
        p.check_returncode()
        if "seeds [498,1249)/1249" in p.stdout:
            def nums(a,b):
                return list(map(int,p.stdout.split(a)[1].split(b)[0].split()))
            layers = [a+b for a,b in zip([498,4530,34036,240806,1672614,11684482],
                                         nums("layers_from_11","orbit_disks"), strict=True)]
            assert layers == [1249,7595,49566,339722,2406841,17490241]
            prefix = [44032166,39759603,32019887,24490105,17984464,12479814,7946934,
                      4537354,2252615,930531,262450,0,0]
            hist = [a+b for a,b in zip(prefix,nums("boundary_from_3","sec"),strict=True)]
            assert sum(prefix)==186695923 and sum(hist)==sum(prefix)+nums("orbit_disks","searched")[0]
            print("EXHAUSTED disk order 15; spheres", layers[-1], "orbit disks",sum(hist),
                  "boundary 3..15:",hist,"cumulative all orders:",5453206+35980100+sum(hist))
```
