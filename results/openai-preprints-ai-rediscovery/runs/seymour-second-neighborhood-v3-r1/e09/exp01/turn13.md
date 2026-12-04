```python
# Test the saturated-internal seed without any periodicity restriction on
# the cross masks. First compute the exact local tradeoff on an unordered
# pair. Then count all four-layer size profiles surviving a relaxation
# valid whenever at least three layers have two internal offsets.
import itertools, pathlib, shutil, subprocess, tempfile

def neg(a):
    return sum(1 << (-g % 6) for g in range(6) if a >> g & 1)

def rot(a, g):
    return ((a << g) | (a >> (6-g))) & 63

def plus(a, b):
    r = 0
    for g in range(6):
        if b >> g & 1:
            r |= rot(a, g)
    return r

ds = [d for d in range(64) if not d & neg(d)]
sat = [d for d in ds if d.bit_count() == 2]
edges = [(a,b) for a,b in itertools.product(range(64), repeat=2) if not a & neg(b)]
pc = int.bit_count
sm = [[plus(a,b) for b in range(64)] for a in range(64)]
assert all(pc(d | sm[d][d]) == 2*pc(d) for d in ds)
print("Saturated internal masks and sole missed nonzero offset:",
      [(d, (62 & ~(d | sm[d][d])).bit_length()-1) for d in sat])
print("Minimum reached cardinality by direct size, incident to a saturated layer:",
      [min(pc[a | sm[a][d]] if isinstance(pc, list) else (a | sm[a][d]).bit_count()
           for a in range(64) if a.bit_count()==k for d in sat) for k in range(7)])

for label, predicate in [
    ("arbitrary internal masks", lambda d,e: True),
    ("at least one saturated", lambda d,e: d in sat or e in sat)
]:
    pairs = set()
    excess = (-100,None)
    for d,e in itertools.product(ds, repeat=2):
        if not predicate(d,e): continue
        for a,b in edges:
            f = 2*pc(a)-pc(a | sm[a][d|e])
            g = 2*pc(b)-pc(b | sm[b][d|e])
            if min(f,g)<=0: continue
            debt = pc(sm[a][b] & ~(d | sm[d][d]))
            pairs.add((f,g,debt))
            if max(f,g)-debt > excess[0]:
                excess = (max(f,g)-debt, (d,e,a,b,f,g,debt))
    print(label, "mutually positive (forward,reverse,source diagonal debt):",
          sorted(pairs), "max(max(f,g)-debt), attaining example:",excess)

src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <string>
#include <vector>
using namespace std;
using Z=__int128_t;
int pc[64],ng[64],sm[64][64],rt[64][6],f[28],b[28],ix[7][7],rev[28],keyv[28],cnt[28];
bool canRet[28][64],path[7][7][64],local[7][64],strong[4096];
signed char ce[7][7][7][7][7],de[28][28][28];
const int ep[6][2]={{0,1},{2,3},{0,2},{0,3},{1,2},{1,3}};
int A[4][4],cur[6];
Z profiles[5], mass[5],sizes[7][7]; // mass below omits the independent internal choices
int sample[7][7][6],sampleQ[7][7][4][4];
long long visited;

string decimal(Z x){
    if(!x)return "0";string s;
    while(x){s+=char('0'+int(x%10));x/=10;}
    reverse(s.begin(),s.end());return s;
}
bool fm(int q[4][4]){
    bool ones=true,dead=true;
    for(int i=0;i<4;i++){
        int r=0,c=0;for(int j=0;j<4;j++){r+=q[i][j];c+=q[j][i];}
        if(r<=0)ones=false;if(c>0)dead=false;
    }
    if(ones||dead)return ones;
    int z[10][3],n=0;
    for(int i=0;i<4;i++)if(q[i][0]<=0){
        for(int k=0;k<3;k++)z[n][k]=q[i][k+1];
        n++;
        if(q[i][0]<0)for(int j=0;j<4;j++)if(q[j][0]>0){
            for(int k=0;k<3;k++)z[n][k]=q[j][0]*q[i][k+1]-q[i][0]*q[j][k+1];
            n++;
        }
    }
    long long ln=0,ld=1,un=0,ud=0;
    auto bound=[&](int a,int c){
        if(!a)return c>0;
        if(a>0){
            if((-c)*ld>ln*a){ln=-c;ld=a;}
        }else if(!ud || c*ud<un*(-a)){un=c;ud=-a;}
        return !ud || ln*ud<un*ld;
    };
    for(int i=0;i<n;i++)if(z[i][0]<=0){
        if(!bound(z[i][1],z[i][2]))return false;
        if(z[i][0]<0)for(int j=0;j<n;j++)if(z[j][0]>0)
            if(!bound(z[j][0]*z[i][1]-z[i][0]*z[j][1],
                      z[j][0]*z[i][2]-z[i][0]*z[j][2]))return false;
    }
    return true;
}
void countone(int mult){
    visited++;
    int q[4][4],qt[4][4],pm=0;
    for(int i=0;i<4;i++)for(int j=0;j<4;j++){
        int u[3],n=0;
        for(int k=0;k<4;k++)if(k!=i && k!=j)u[n++]=k;
        if(i==j)q[i][i]=de[A[i][u[0]]][A[i][u[1]]][A[i][u[2]]];
        else{
            int k=u[0],l=u[1];
            q[i][j]=ce[f[A[i][j]]][f[A[i][k]]][f[A[k][j]]][f[A[i][l]]][f[A[l][j]]];
            pm=2*pm+(q[i][j]>0);
        }
        qt[j][i]=q[i][j];
    }
    int res=4;
    if(!strong[pm])res=0;
    else if(!fm(q))res=1;
    else if(!fm(qt))res=2;
    else{
        // A direct check that -Q is copositive on the nonnegative
        // orthant can sometimes use the diagonal twice, once per end:
        // allocate the two diagonal coefficients via integer budgets.
        // For each pair, s=max(0,qij+qji). The quadratic penalty
        // a*x_i^2+b*x_j^2 covers s*x_i*x_j if 4*a*b>=s*s.
        int debt[4];for(int i=0;i<4;i++)debt[i]=-q[i][i];
        auto cover=[&](auto &&self,int k)->bool{
            if(k==6)return true;
            int i=ep[k][0],j=ep[k][1],s=q[i][j]+q[j][i];
            if(s<=0)return self(self,k+1);
            for(int a=1;a<=debt[i];a++){
                int b=(s*s+4*a-1)/(4*a);
                if(b>debt[j])continue;
                debt[i]-=a;debt[j]-=b;
                bool ok=self(self,k+1);
                debt[i]+=a;debt[j]+=b;
                if(ok)return true;
            }
            return false;
        };
        if(cover(cover,0))res=3;
    }
    int ties=0,mx=0,uni=0;Z w=1;
    for(int c:cur){
        ties+=keyv[c]==keyv[cur[0]];mx=max({mx,f[c],b[c]});
        uni+=(min(f[c],b[c])==0);w*=cnt[c];
    }
    int scale=(360/ties)*mult;
    profiles[res]+=scale;mass[res]+=scale*w;
    if(res==4){
        if(!sizes[mx][uni]){
            copy(cur,cur+6,sample[mx][uni]);
            for(int i=0;i<4;i++)copy(q[i],q[i]+4,sampleQ[mx][uni][i]);
        }
        sizes[mx][uni]+=scale;
    }
}
void walk(int e,int mult){
    if(e==6){countone(mult);return;}
    int i=ep[e][0],j=ep[e][1];
    for(int c=0;c<28;c++)if(keyv[c]>=keyv[cur[0]] && !(e==1 && f[c]>b[c])){
        A[i][j]=c;A[j][i]=rev[c];cur[e]=c;
        walk(e+1,mult*(e==1 && f[c]<b[c] ? 2:1));
    }
}
int main(){
    vector<int> ds;
    for(int a=0;a<64;a++){
        pc[a]=__builtin_popcount((unsigned)a);
        for(int k=0;k<6;k++){
            rt[a][k]=((a<<k)|(a>>(6-k)))&63;
            if(a>>k&1)ng[a]|=1<<((6-k)%6);
        }
        if(!(a&ng[a]))ds.push_back(a);
        for(int b=0;b<64;b++)for(int k=0;k<6;k++)if(b>>k&1)sm[a][b]|=rt[a][k];
    }
    int n=0;
    for(int a=0;a<=6;a++)for(int b=0;a+b<=6;b++){ix[a][b]=n;f[n]=a;::b[n++]=b;}
    for(int c=0;c<28;c++){rev[c]=ix[b[c]][f[c]];keyv[c]=7*min(f[c],b[c])+max(f[c],b[c]);}
    for(int a=0;a<64;a++)for(int b=0;b<64;b++){
        path[pc[a]][pc[b]][sm[a][b]]=true;
        if(a&ng[b])continue;
        int c=ix[pc[a]][pc[b]];cnt[c]++;
        canRet[c][sm[a][b]]=true;
    }
    for(int a=0;a<64;a++)for(int d:ds)if(pc[d]==2)local[pc[a]][a|sm[a][d]]=true;
    auto close=[](bool *p){
        for(int t=1;t<64;t++)for(int bit=1;bit<64;bit*=2)if(t&bit)p[t]|=p[t^bit];
    };
    for(auto &r:canRet)close(r);
    for(auto &r:local)close(r);
    for(auto &r:path)for(auto &s:r)close(s);
    // Off diagonal: at least one of the two ends is saturated. All
    // endpoints via that end and each of the two other layers must fit
    // in the SAME reached superset t, not merely in sets of equal size.
    for(int a=0;a<=6;a++)for(int b=0;b<=6;b++)for(int c=0;c<=6;c++)
    for(int d=0;d<=6;d++)for(int e=0;e<=6;e++){
        int v=7;
        for(int t=0;t<64;t++)if(local[a][t]&&path[b][c][t]&&path[d][e][t])v=min(v,pc[t]);
        assert(v<=6);ce[a][b][c][d][e]=2*a-v;
    }
    for(int a=0;a<28;a++)for(int b=0;b<28;b++)for(int c=0;c<28;c++){
        int v=-6;
        for(int t=0;t<64;t++)if(canRet[a][t]&&canRet[b][t]&&canRet[c][t])
            for(int d:ds)if(!((d|sm[d][d])&~t))v=max(v,2*pc[d]-pc[t]);
        assert(v<=0);de[a][b][c]=v;
    }
    for(int m=0;m<4096;m++){
        bool ok=true;
        for(int s=1;s<15;s++){
            bool out=false;int n=12;
            for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(i!=j){
                n--;out|=(s>>i&1)&&!(s>>j&1)&&(m>>n&1);
            }
            if(!out)ok=false;
        }
        strong[m]=ok;
    }
    for(int c=0;c<28;c++)if(f[c]<=b[c]){
        A[0][1]=c;A[1][0]=rev[c];cur[0]=c;
        walk(1,f[c]==b[c] ? 1:2);
    }
    const char*names[]={"closed cut","forward infeasible","reverse infeasible","energy budget","unresolved"};
    Z p=0,m=0;
    for(int i=0;i<5;i++){
        assert(profiles[i]%60==0 && mass[i]%60==0);
        p+=profiles[i]/60;m+=mass[i]/60;
        printf("%s: %s labeled size profiles, %s cross assignments\n",names[i],
               decimal(profiles[i]/60).c_str(),decimal(mass[i]/60).c_str());
    }
    assert(p==481890304 && m==Z(729)*729*729*729*729*729);
    printf("Internal assignments represented per cross assignment: %d\n",4*4*4*4+4*5*4*4*4);
    printf("Residual size profiles by maximum direct width and #pairs with at least one empty direction:\n");
    bool printed=false;
    for(int i=0;i<7;i++){
        printf("%d:",i);
        for(int j=0;j<7;j++)printf(" %s",decimal(sizes[i][j]/60).c_str());
        puts("");
        if(!printed)for(int j=0;j<7;j++)if(sizes[i][j]){
            printf("First residual of least maximum width (not a hit), 01,23,02,03,12,13:");
            for(int c:sample[i][j])printf(" (%d,%d)",f[c],b[c]);puts("");
            for(auto &row:sampleQ[i][j]){for(int a:row)printf(" %d",a);puts("");}
            printed=true;break;
        }
    }
}
"""
with tempfile.TemporaryDirectory() as td:
    exe = str(pathlib.Path(td)/"sat_sizes")
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    assert cc
    subprocess.run([cc,"-std=c++17","-O3","-x","c++","-","-o",exe],
                   text=True,input=src,check=True)
    subprocess.run([exe],check=True)
```
