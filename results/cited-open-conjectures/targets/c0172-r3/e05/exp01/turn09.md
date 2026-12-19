```python
from itertools import product, combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
import subprocess
from pysat.solvers import Solver

def canonical(p):
    d = {}
    return tuple(d.setdefault(c, len(d)) for c in p)

spec = [(61,2),(765,4),(1005,1),(15101,2),(26605,4),(68470315245,1),(45,1)]
patterns = sorted(set(map(canonical, product(range(4), repeat=4))))
graphs, exact, capped = [], [], []
for g,k in spec:
    n = next(n for n in range(4,12) if g < 1<<(n*(n-1)//2))
    for rot in range(k):
        order = [(rot+j)%4 for j in range(4)] + list(range(4,n))
        edges = [(order.index(i),order.index(j)) for j in range(n) for i in range(j)
                 if g>>(j*(j-1)//2+i)&1]
        graphs.append((n,edges))
        adj = [set() for _ in range(n)]
        for a,b in edges:
            adj[a].add(b); adj[b].add(a)
        tab = {}
        for p in patterns:
            rs = set()
            for z in product(range(4),repeat=n-4):
                phi = p+z
                m = tuple(sum(1<<c for c in {phi[j] for j in nb}) for nb in adj)
                if all(m[j].bit_count() >= min(3,len(adj[j])) for j in range(4,n)):
                    rs.add(m[:4])
            tab[p] = rs
        full = {}
        for p in product(range(4),repeat=4):
            inv = list(dict.fromkeys(p)); inv += sorted(set(range(4))-set(inv))
            img = [sum(1<<inv[c] for c in range(4) if m>>c&1) for m in range(16)]
            full[p] = {tuple(img[m] for m in r) for r in tab[canonical(p)]}
        exact.append(full)
        capped.append({p:{tuple(15 if m.bit_count()>=3 else m for m in r) for r in rs}
                       for p,rs in full.items()})

def rev(p):
    return p[0],p[3],p[2],p[1]

mirror = [capped.index({p:{rev(r) for r in tab[rev(p)]} for p in tab}) for tab in capped]
plain = list(map(int, """0 1 3 4 5 14 15 16 17 18 19 20 21 22 23 24 27 29 33 42 43 44 46 47 50 55 56 57 60 61 70 71 85 99 113 117 155 169 183 187 196 197 198 199 200 201 202 203 204 207 208 209 210 211 212 213 214 215 216 217 218 219 220 221 222 223 224 225 229 238 239 240 243 244 245 246 250 251 252 253 266 267 280 281 285 288 294 295 299 308 309 313 314 320 322 323 327 330 336 337 351 365 378 379 383 393 395 406 407 409 428 433 456 461 462 463 465 506 508 512 517 576 578 582 587 588 589 602 603 616 617 621 644 649 658 659 673 687 700 701 705 757 770 771 775 784 785 787 788 798 799 820 825 840 844 854 857 890 895 898 903 904 909 968 973 974 979 980 981 982 983 984 988 993 994 995 996 997 1000 1001 1002 1003 1007 1024 1026 1030 1035 1177 1190 1191 1193 1198 1247 1289 1373 1386 1387 1389 1443 1569 1571 1582 1583 1585 1588 1591 1598 1600 1604 1609 1626 1631 1632 1637 1638 1639 1641 1653 1682 1684 1688 1693 1737 1752 1754 1758 1763 1765 1779 1835 1877 1961 1975 2170 2171 2366 2367 2369 2374 2549 2551 2562 2563 2565 2578 2580 2584 2589 2606 2611 2612 2617 2618 2619 2621 2662 2664 2668 2673 2732 2734 2738 2743""".split()))
hole = list(map(int, """2744 2745 2746 2747 2748 2749 2751 2752 2757 2758 2759 2760 2761 2762 2763 2764 2765 2766 2767 2768 2769 2770 2771 2772 2773 2777 2780 2785 2786 2787 2788 2791 2793 2794 2799 2800 2801 2804 2814 2815 2817 2829 2836 2841 2842 2843 2847 2850 2855 2856 2857 2858 2861 2862 2863 2864 2869 2871 2885 2899 2913 2926 2927 2928 2931 2932 2933 2934 2939""".split()))
assert (len(plain),len(hole)) == (263,69)
lines = [" ".join(map(str,seq)) for seq in (mirror,plain,hole)]
for t,tab in enumerate(capped):
    for p,rs in tab.items():
        for r in rs:
            lines.append(" ".join(map(str,(sum(c*4**(3-j) for j,c in enumerate(p)),t,*r))))

src = r'''
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
struct R{int h,m,u,k;};
vector<R> T[256][15];
int pc(int x){return __builtin_popcount(x);}
int ix(int a,int b,int c,int d){return ((a*4+b)*4+c)*4+d;}
int E(int i,int j){if(i>j)swap(i,j);return 4+j*(j-1)/2+i;}
int cn(int x,int n){int cm[4]={-1,-1,-1,-1},next=0,y=0;
 for(int j=0;j<n;j++){int c=x>>(2*j)&3;if(cm[c]<0)cm[c]=next++;y|=cm[c]<<(2*j);}return y;}
using Bits=vector<U>;
bool sub(const Bits&a,const Bits&b){for(int j=0;j<(int)a.size();j++)if(a[j]&~b[j])return false;return true;}
int en(int x,int y,int z){return (x*15+y)*15+z;}
int de(int w,int j){return j==0?w/225:j==1?w/15%15:w%15;}
int flip_[15],tr[24][4][3375],perm_[24][4],map_[4][3375];
vector<int> words,gl;
struct Site{
 vector<Bits> global;
 void setup(int i){
  int vars[7],role=0;
  auto u=[i](int j){return (i+1+j)%4;};
  for(int j=0;j<3;j++){
   vars[2*j]=E(u((j+2)%3),u(j));vars[2*j+1]=u(j);
   int o=u((j+1)%3);if((o-i+4)%4==1||((o-i+4)%4==2&&i<o))role|=1<<j;
  }
  vars[6]=E(i,u(0));int lookup[16384]={};
  vector<Bits> rows(words.size());int col=0;
  for(int p=0;p<16384;p++)if(cn(p,7)==p){
   int a[7];for(int j=0;j<7;j++)a[j]=p>>(2*j)&3;
   lookup[p]=col;if(col%64==0)for(auto&r:rows)r.push_back(0);
   U bit=1ULL<<(col++%64);
   for(int h=0;h<4;h++){
    int I[3];for(int j=0;j<3;j++)I[j]=ix(h,a[2*j],a[2*j+1],a[(2*j+2)%6]);
    for(int id=0;id<(int)words.size();id++){
     if(rows[id].back()&bit)continue;
     int w=words[id];
     for(auto x:T[I[0]][de(w,0)])if(pc(x.u|1<<a[6])>=3)
      for(auto y:T[I[1]][de(w,1)])if(!(role&2)||pc(y.m|x.k)>=3)
       for(auto z:T[I[2]][de(w,2)])if(pc(x.h|y.h|z.h)>=3&&(!(role&4)||pc(z.m|y.k)>=3)&&(!(role&1)||pc(x.m|z.k)>=3)){
        rows[id].back()|=bit;goto done;
       }
     done:;
    }
   }
  }
  vector<pair<int,int>> sz;
  for(int j=0;j<(int)rows.size();j++){
   int s=0;for(U v:rows[j])s+=__builtin_popcountll(v);sz.emplace_back(s,j);
  }
  sort(sz.begin(),sz.end());vector<int> reps;
  for(auto [s,j]:sz){
   int best=-1;
   for(int r=(int)reps.size()-1;r>=0;r--)if(sub(rows[reps[r]],rows[j])){best=r;break;}
   if(best<0){best=reps.size();reps.push_back(j);}
   map_[i][words[j]]=best;
  }
  global.assign(reps.size(),Bits((gl.size()+63)/64));
  for(int k=0;k<(int)gl.size();k++){
   int p=0;for(int j=0;j<7;j++)p|=(gl[k]>>(2*vars[j])&3)<<(2*j);
   int b=lookup[cn(p,7)];for(int j=0;j<(int)reps.size();j++)
    if(rows[reps[j]][b/64]>>(b%64)&1)global[j][k/64]|=1ULL<<(k%64);
  }
 }
} S[4];
struct Pair{
 int n,m;vector<Bits> R;
 void setup(int i,int j){
  n=S[i].global.size();m=S[j].global.size();
  for(auto&a:S[i].global)for(auto&b:S[j].global){
   Bits x=a;for(int k=0;k<(int)b.size();k++)x[k]&=b[k];R.push_back(move(x));
  }
 }
} L,H;
int main(){
 for(int&x:flip_)cin>>x;
 vector<int> plain(263),hole(69);
 for(auto*list:{&plain,&hole})for(int&w:*list){cin>>w;w=en(w/196,w/14%14,w%14);}
 int p,t,a,b,c,d;while(cin>>p>>t>>a>>b>>c>>d)T[p][t].push_back({a,b,c,d});
 for(int w=0;w<3375;w++)if((de(w,0)==14)+(de(w,1)==14)+(de(w,2)==14)<=1)words.push_back(w);
 for(int x=0;x<(1<<20);x++)if(cn(x,10)==x)gl.push_back(x);
 mt19937 gen(913);shuffle(gl.begin(),gl.end(),gen);
 for(int i=0;i<4;i++)S[i].setup(i);
 L.setup(0,1);H.setup(2,3);
 vector<vector<unsigned char>> ok(L.R.size(),vector<unsigned char>(H.R.size()));
 for(int i=0;i<(int)L.R.size();i++)for(int j=0;j<(int)H.R.size();j++){
  auto&a=L.R[i];auto&b=H.R[j];for(int k=0;k<(int)a.size();k++)if(a[k]&b[k]){ok[i][j]=1;break;}
 }
 array<int,4> prm={0,1,2,3};int q=0;
 do{
  for(int i=0;i<4;i++){
   int u[3],dest=prm[i];perm_[q][i]=dest;
   for(int j=0;j<3;j++){int v=prm[(i+1+j)%4];u[j]=(v-dest+3)%4;assert(u[j]>=0&&u[j]<3);}
   bool rev=(u[0]+1)%3!=u[1];
   for(int w:words){
    int f[3];for(int j=0;j<3;j++){int t=de(w,j);f[u[j]]=rev?flip_[t]:t;}
    tr[q][i][w]=map_[dest][en(f[0],f[1],f[2])];
   }
  }
  q++;
 }while(next_permutation(prm.begin(),prm.end()));
 using B5=array<U,5>;
 for(int h:{1,0}){
  auto& domain=h?hole:plain;
  vector<unordered_map<U,B5>> cache(24);
  for(int x:domain)for(int y:plain)for(int z:plain){
   B5 remain={~0ULL,~0ULL,~0ULL,~0ULL,127};
   for(int s=0;s<24;s++){
    int v[4]={},ts[]={x,y,z};
    for(int j=0;j<3;j++)v[perm_[s][j]]=tr[s][j][ts[j]];
    U key=((U(v[0])*L.m+v[1])*H.n+v[2])*H.m+v[3];
    auto[it,add]=cache[s].try_emplace(key);
    if(add){
     B5& reject=it->second;
     for(int j=0;j<263;j++){
      v[perm_[s][3]]=tr[s][3][plain[j]];
      if(!ok[v[0]*L.m+v[1]][v[2]*H.m+v[3]])reject[j/64]|=1ULL<<(j%64);
     }
    }
    U any=0;for(int i=0;i<5;i++)any|=(remain[i]&=it->second[i]);
    if(!any)break;
   }
   for(int k=0;k<5;k++)for(U bits=remain[k];bits;bits&=bits-1){
    cout<<h;
    for(int w:{x,y,z,plain[k*64+__builtin_ctzll(bits)]})cout<<" "<<(de(w,0)*14+de(w,1))*14+de(w,2);
    cout<<"\n";
   }
  }
 }
}
'''
with TemporaryDirectory() as tmp:
    w=Path(tmp);(w/"finish.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","-march=native","finish.cpp","-o","finish"],cwd=w,check=True)
    data = subprocess.run(["./finish"],cwd=w,input="\n".join(lines),text=True,check=True,stdout=subprocess.PIPE).stdout
residual = [tuple(map(int,line.split())) for line in data.splitlines()]
assert Counter(row[0] for row in residual)=={1:403,0:682}
print("reproduced residual counts",Counter(row[0] for row in residual),flush=True)

def E(a,b):
    a,b=sorted((a,b))
    return 4+b*(b-1)//2+a
cells = []
for i in range(4):
    u = [(i+1+j)%4 for j in range(3)]
    for j in range(3):
        cells.append((10+i,E(u[j-1],u[j]),u[j],E(u[j],u[(j+1)%3])))

def types(row):
    return tuple(t for x in row[1:] for t in (x//196,x//14%14,x%14))

def build(ts):
    adj=[set() for _ in range(14)]
    local=[]
    for f,t in zip(cells,ts):
        n,edges = graphs[t]
        vertices=list(f)+list(range(len(adj),len(adj)+n-4))
        adj.extend(set() for _ in range(n-4))
        nb=[set() for _ in range(4)]
        for i,j in edges:
            a,b=vertices[i],vertices[j]
            adj[a].add(b);adj[b].add(a)
            if i<4:nb[i].add(b)
            if j<4:nb[j].add(a)
        local.append(nb)
    assert sum(map(len,adj))//2 == 3*len(adj)-6-(14 in ts)
    return adj,local

def solve(adj):
    def lit(v,c): return 1+4*v+c
    clauses=[]
    for v,N in enumerate(adj):
        x=[lit(v,c) for c in range(4)]
        clauses.append(x)
        clauses.extend([-a,-b] for a,b in combinations(x,2))
        k=min(3,len(N))
        if k:
            for C in combinations(range(4),5-k):
                clauses.append([lit(w,c) for w in N for c in C])
    with Solver(name="g4",bootstrap_with=clauses) as s:
        if not s.solve():return None
        model=set(s.get_model())
        return tuple(next(c for c in range(4) if lit(v,c) in model) for v in range(len(adj)))

def mask(phi,nb):
    return sum(1<<c for c in {phi[j] for j in nb})

for h in (1,0):
    group=[(row,types(row)) for row in residual if row[0]==h]
    unseen=set(range(len(group)))
    checked,certs,unsat=[],0,[]
    example=None
    for j,(row,ts) in enumerate(group):
        adj,local=build(ts)
        phi=solve(adj)
        if phi is None:
            unsat.append(row)
            continue
        cnt=[len({phi[w] for w in N}) for N in adj]
        assert all(c>=min(3,len(N)) for c,N in zip(cnt,adj))
        checked.append(len(adj))
        if example is None: example=(row,"".join(map(str,phi)),tuple(cnt))
        if j not in unseen: continue
        certs+=1
        supports=[]
        for f,nb,t in zip(cells,local,ts):
            p=tuple(phi[v] for v in f)
            demand=tuple(mask(phi,a) for a in nb)
            assert demand in exact[t][p]
            supports.append({s for s,tab in enumerate(exact) if any(
                all((a&b)==a for a,b in zip(demand,r)) for r in tab[p])})
        covered={k for k in unseen if all(t in sup for t,sup in zip(group[k][1],supports))}
        assert j in covered
        unseen.difference_update(covered)
    assert {group[j][0] for j in unseen}==set(unsat)
    print("hole",h,"individual SAT witnesses checked",len(checked),"orders",(min(checked),max(checked)),
          "witness boxes using actual mask supersets",certs,"UNSAT",len(unsat),unsat[:5],flush=True)
    print("first residual, direct coloring, neighbor-color counts:",example,flush=True)
print("total oriented fillings per cell",sum((2,5,20,100,570,3542,23400,161820)))
```
