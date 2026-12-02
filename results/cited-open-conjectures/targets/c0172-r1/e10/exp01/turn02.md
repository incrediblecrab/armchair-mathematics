```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import os, shutil, subprocess, tempfile

disks = []
def add(group, name, faces):
    faces = [tuple(f) for f in faces]
    edges = Counter(tuple(sorted(e)) for f in faces for e in combinations(f, 2))
    n = 1 + max(map(max, faces))
    assert n - len(edges) + len(faces) == 1 and set(edges.values()) == {1, 2}
    disks.append((group, name, faces))

@lru_cache(None)
def caps(p):
    if len(p) == 2:
        return ((),)
    return tuple(((p[0], p[j], p[-1]),) + a + b
                 for j in range(1, len(p)-1)
                 for a in caps(p[:j+1]) for b in caps(p[j:]))

def rings(r, k):
    for bars in combinations(range(r+k-1), r-1):
        z = (-1,) + bars + (r+k-1,)
        w = tuple(b-a-1 for a,b in zip(z,z[1:]))
        if max(w) == k or w != min(v[i:]+v[:i] for v in (w,w[::-1]) for i in range(r)):
            continue
        j, strip = 0, []
        for i, t in enumerate(w):
            for _ in range(t):
                strip.append((i,r+j,r+(j+1)%k))
                j = (j+1)%k
            strip.append((i,(i+1)%r,r+j))
        assert j == 0
        polygon = tuple(range(r,r+k))
        cone = tuple((r+i,r+(i+1)%k,r+k) for i in range(k))
        for ci, cap in enumerate(caps(polygon)+(cone,)):
            add('ring'+str(k), (r,k,w,ci), strip+list(cap))

def meshes(w,h):
    seen = set()
    for mask in range(1<<((w-1)*(h-1))):
        F = []
        for y in range(h-1):
            for x in range(w-1):
                a = w*y+x
                b,d,c = a+1,a+w,a+w+1
                F += [(a,b,d),(b,c,d)] if mask>>(y*(w-1)+x)&1 else [(a,b,c),(a,c,d)]
        keys = []
        for transpose in range(1+(w==h)):
            for fx in range(2):
                for fy in range(2):
                    perm = []
                    for v in range(w*h):
                        x,y = v%w,v//w
                        if transpose: x,y = y,x
                        perm.append((w-1-x if fx else x)+w*(h-1-y if fy else y))
                    keys.append(tuple(sorted(tuple(sorted(perm[v] for v in f)) for f in F)))
        key = min(keys)
        if key not in seen:
            seen.add(key)
            add('mesh',(w,h,mask),F)

for k in (3,4):
    for r in range(5,10):
        rings(r,k)
meshes(4,4)
meshes(5,3)
for r in range(5,10):
    rings(r,5)

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using K=uint64_t;
int pc(int s){return __builtin_popcount((unsigned)s);}
int ix(int s){return __builtin_ctz((unsigned)s);}
#define EACH(v,s) for(int zz##v=(s),v; zz##v && ((v=ix(zz##v)),true); zz##v&=zz##v-1)
struct Part {
    int s,p; bool rim; K blocked;
    unordered_map<K,bool> table;
};
int n,m,N[30],dem[30],col[30],H[30],fm[60],orderV[30],lengthV,idx;
array<int,3> F[60];
K incident[30],M;
Part *A,*B;
int ports,shared;
unordered_set<K> visited;
unordered_map<K,int> sharedFlags;
long long bins[4], sb[5];
string witness;
struct Stats{
    long long disks=0,cases=0,rows=0,joint=0,two=0,negative=0,miss=0,missWords=0,sh[30]={};
};
map<string,Stats> stats;
struct Record{
    long long num=2,den=1; int id=-1,a,b,p;
    K mask; array<long long,4> bins; array<long long,5> sb; string word;
};
map<string,Record> best;
K key(int vs){
    int names[4]={-1,-1,-1,-1},next=0;
    K code=0;
    EACH(v,vs){
        int &t=names[col[v]];
        if(t<0)t=next++;
        code=(code<<2)|t;
    }
    return code;
}
bool extend(const Part &a,int left){
    int choose=0,tight=100;
    EACH(u,a.s){
        int ns=N[u],avail=ns&left,seen=0;
        EACH(v,ns&~left)seen|=1<<col[v];
        int need=dem[u]-pc(seen);
        if(need<=0)continue;
        int slack=pc(avail)-need;
        if(slack<0)return false;
        if(slack<tight){tight=slack;choose=avail&-avail;}
    }
    if(!choose){EACH(v,left)col[v]=0;return true;}
    int v=ix(choose);
    for(int c=0;c<4;c++){
        col[v]=c;
        if(extend(a,left^choose))return true;
    }
    return false;
}
bool table(Part &a){
    K code=key(a.p);
    auto it=a.table.find(code);
    if(it!=a.table.end())return it->second;
    bool ok=extend(a,a.s);
    a.table.emplace(code,ok);
    return ok;
}
void saveWitness(){
    assert(extend(*A,A->s) && extend(*B,B->s));
    vector<int> colors(col,col+n);
    vector<vector<int>> adj(n);
    for(int v=0;v<n;v++){EACH(w,N[v])adj[v].push_back(w);}
    for(int i=0;i<m;i++)if(M>>i&1){
        int seen=0,id=colors.size();
        adj.emplace_back();
        for(int v:F[i]){
            seen|=1<<col[v];
            adj[v].push_back(id);adj[id].push_back(v);
        }
        assert(pc(seen)==3);colors.push_back(ix(15^seen));
    }
    for(unsigned v=0;v<colors.size();v++){
        int seen=0;
        for(int w:adj[v])seen|=1<<colors[w];
        assert(pc(seen)>=min(3,(int)adj[v].size()));
    }
    for(int c:colors)witness+=char('0'+c);
}
void color(int pos){
    if(pos==lengthV){
        if(!visited.insert(key(ports)).second)return;
        bool x=table(*A),y=table(*B);
        bins[x+2*y]++;
        sharedFlags[key(shared)]|=x+2*y+4*(x&&y);
        if(x&&y&&witness.empty())saveWitness();
        return;
    }
    int v=orderV[pos],seen=0;
    EACH(w,H[v])seen|=1<<col[w];
    for(int c=0;c<4;c++)if(!(seen>>c&1)){
        col[v]=c;color(pos+1);
    }
}
void record(const string &what,long long num,long long den){
    auto &r=best[what];
    if(!den || num*r.den>=r.num*den)return;
    r.num=num;r.den=den;r.id=idx;r.a=A->s;r.b=B->s;r.mask=M;r.word=witness;r.p=shared;
    copy(bins,bins+4,r.bins.begin());copy(sb,sb+5,r.sb.begin());
}
void runPair(Stats &st){
    ports=A->p|B->p;shared=A->p&B->p;
    int touch=((1<<n)-1)^(A->s|B->s);
    EACH(v,touch)if(!(incident[v]&M))return;
    fill(H,H+n,0);
    for(int i=0;i<m;i++)if(M>>i&1)for(int v:F[i])H[v]|=fm[i]^(1<<v);
    int root=__builtin_ctzll(M),used=fm[root];lengthV=0;
    for(int j=0;j<3;j++)col[F[root][j]]=j;
    while(used!=touch){
        int score=-1,w=-1;
        EACH(v,touch^used){
            int t=32*pc(H[v]&used)+pc(H[v]);
            if(t>score){score=t;w=v;}
        }
        orderV[lengthV++]=w;used|=1<<w;
    }
    used=fm[root];
    for(int j=0;j<lengthV;j++){
        int v=orderV[j];
        H[v]&=used;used|=1<<v;
    }
    visited.clear();sharedFlags.clear();witness.clear();
    fill(bins,bins+4,0);fill(sb,sb+5,0);
    color(0);
    for(auto kv:sharedFlags)sb[kv.second==7?4:kv.second]++;
    long long j=bins[3],a=j+bins[1],b=j+bins[2],rows=visited.size();
    if(!j){
        cout<<"EMPTY "<<idx<<" "<<A->s<<" "<<B->s<<" "<<M<<endl;
        exit(0);
    }
    st.cases++;st.rows+=rows;st.joint+=j;st.sh[pc(shared)]++;
    st.negative+=j*rows<a*b;st.two+=bins[1]&&bins[2];
    st.miss+=sb[3]>0;st.missWords+=sb[3];
    record("joint_over_all",j,rows);
    if(bins[1]&&bins[2])record("joint_over_smaller",j,min(a,b));
    record("shared_joint_over_intersection",sb[4],sb[3]+sb[4]);
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    auto start=chrono::steady_clock::now();
    string group;
    while(cin>>idx>>group>>n>>m){
        if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>208)break;
        int multiplicity[30][30]={};
        fill(N,N+n,0);fill(incident,incident+n,0);
        for(int i=0;i<m;i++){
            fm[i]=0;for(int &v:F[i]){cin>>v;fm[i]|=1<<v;incident[v]|=K(1)<<i;}
            for(int v:F[i]){
                N[v]|=fm[i]^(1<<v);
                for(int w:F[i])multiplicity[v][w]++;
            }
        }
        vector<int> rim;
        for(int v=0;v<n;v++){
            dem[v]=min(3,pc(N[v]));
            for(int w=0;w<v;w++)if(multiplicity[v][w]==1)rim.push_back((1<<v)|(1<<w));
        }
        vector<Part> parts;
        for(int s=1;s<(1<<n);s++)if(pc(s)<=6){
            int done=0,front=s&-s,adj=0;
            K blocked=0;
            while(front){
                int bit=front&-front,v=ix(bit);
                done|=bit;adj|=N[v];blocked|=incident[v];
                front=(front|N[v])&s&~done;
            }
            if(done!=s)continue;
            bool r=any_of(rim.begin(),rim.end(),[&](int e){return (e&s)==e;});
            parts.push_back({s,adj&~s,r,blocked,{}});
        }
        Stats &st=stats[group];st.disks++;
        for(auto &a:parts)if(a.rim)for(auto &b:parts){
            if(((a.s|a.p)&b.s)||(b.rim&&b.s<a.s)||pc(a.p&b.p)<2)continue;
            A=&a;B=&b;M=((K(1)<<m)-1)&~(a.blocked|b.blocked);
            if(M)runPair(st);
        }
    }
    for(auto &kv:stats){
        auto &s=kv.second;
        cout<<"GROUP "<<kv.first<<" disks "<<s.disks<<" tested "<<s.cases
            <<" rows "<<s.rows<<" joint "<<s.joint<<" two_sided "<<s.two
            <<" negative "<<s.negative<<" missed_shared_instances "<<s.miss
            <<" missed_shared_words "<<s.missWords<<" shared_hist";
        for(int i=2;i<30;i++)if(s.sh[i])cout<<" "<<i<<":"<<s.sh[i];cout<<"\n";
    }
    for(auto &kv:best){
        auto &r=kv.second;
        cout<<"MIN "<<kv.first<<" "<<r.num<<"/"<<r.den<<" "<<r.id<<" "<<r.a<<" "<<r.b
            <<" "<<r.mask<<" "<<r.p<<" bins";
        for(auto t:r.bins)cout<<" "<<t;
        cout<<" sharedbins";for(auto t:r.sb)cout<<" "<<t;
        cout<<" witness "<<r.word<<"\n";
    }
}
'''

def independent(F,M):
    from pysat.solvers import Solver
    n = max(map(max,F))+1
    N = [set() for _ in range(n)]
    for f in F:
        for a,b in combinations(f,2):
            N[a].add(b); N[b].add(a)
    for i in M:
        x = len(N)
        N.append(set(F[i]))
        for v in F[i]: N[v].add(x)
    def lit(v,c): return 4*v+c+1
    with Solver(name='g3') as sol:
        for v,S in enumerate(N):
            sol.add_clause([lit(v,c) for c in range(4)])
            for c,d in combinations(range(4),2):
                sol.add_clause([-lit(v,c),-lit(v,d)])
            for bad in combinations(range(4),min(3,len(S))-1):
                sol.add_clause([lit(w,c) for w in S for c in range(4) if c not in bad])
        return sol.solve()

data = '\n'.join(f"{i} {g} {max(map(max,F))+1} {len(F)} "+
                 ' '.join(str(v) for f in F for v in f)
                 for i,(g,_,F) in enumerate(disks))
print("PARAMETER CASES",dict(Counter(g for g,_,_ in disks)),flush=True)
with tempfile.TemporaryDirectory() as td:
    cc = shutil.which('g++') or shutil.which('clang++')
    assert cc, 'C++ compiler unavailable'
    exe = os.path.join(td,'pairs')
    subprocess.run([cc,'-O3','-std=c++17','-x','c++','-','-o',exe],input=src,text=True,check=True)
    res = subprocess.run([exe],input=data,text=True,capture_output=True,check=True)
def members(s):
    return [i for i in range(s.bit_length()) if s>>i&1]
for line in res.stdout.splitlines():
    print(line)
    x = line.split()
    if x[0] in ('MIN','EMPTY'):
        off = 3 if x[0]=='MIN' else 1
        i,a,b,m = map(int,x[off:off+4])
        group,name,F = disks[i]
        print('REBUILD',group,name,'A',members(a),'B',members(b),'faces',F,'center_indices',members(m))
        if x[0]=='EMPTY': print('INDEPENDENT_ORIGINAL_SAT',independent(F,members(m)))
```
