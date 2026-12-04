```python
# Census over ALL four-layer cross-cardinality profiles, not just coset
# families. Couple forward and backward two-step endpoints through each
# intermediate layer. This gives a sharp upper bound on Qij + Qji that
# need not equal the sum of the separate maxima.
import pathlib, shutil, subprocess, tempfile

src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using Z=__int128_t;
using Clock=chrono::steady_clock;
struct EF { int f,b,code; };
int pc[64],rotm[64][6],negm[64],addm[64][64],code[7][7],rev[28],cnt[28],F[28],B[28];
int abkey[28],tri[28][28],diag[28][28][28];
unsigned char valid[406][4096],returns[28][64];
signed char fo[7][7][7][7][7],sym[28][406][406];
bool strong[4096];
const int ep[6][2]={{0,1},{2,3},{0,2},{0,3},{1,2},{1,3}};
vector<EF> edges;
vector<int> ds;
int A[4][4],cur[6];
Z total[5],patterns[5],density[7][2];
long long visited,stages[5];
string dec(Z x){if(!x)return "0";string s;while(x){s+=char('0'+int(x%10));x/=10;}reverse(s.begin(),s.end());return s;}

bool fm(const int q[4][4],int n){
    // Strict feasibility for x>0. Fix the last variable to 1.
    bool ones=true,dead=true;
    for(int i=0;i<n;i++){
        int r=0,c=0;bool pos=false;
        for(int j=0;j<n;j++){r+=q[i][j];c+=q[j][i];pos|=q[i][j]>0;}
        if(!pos)return false;
        if(r<=0)ones=false;
        if(c>0)dead=false;
    }
    if(ones || dead)return ones;
    int a[12][4]={},m=n;
    for(int i=0;i<n;i++)copy(q[i],q[i]+n,a[i]);
    if(n==4){
        int z[12][3],v=0;
        for(int i=0;i<m;i++)if(a[i][0]<=0){
            for(int k=0;k<3;k++)z[v][k]=a[i][k+1];
            v++;
            if(a[i][0]<0)for(int j=0;j<m;j++)if(a[j][0]>0){
                for(int k=0;k<3;k++)z[v][k]=a[j][0]*a[i][k+1]-a[i][0]*a[j][k+1];
                v++;
            }
        }
        m=v;n=3;
        for(int i=0;i<m;i++)copy(z[i],z[i]+3,a[i]);
    }
    long long ln=0,ld=1,un=0,ud=0;
    auto bound=[&](int b,int c){
        if(!b)return c>0;
        if(b>0){
            if((-c)*ld>ln*b){ln=-c;ld=b;}
        }else if(!ud || c*ud<un*(-b)){un=c;ud=-b;}
        return !ud || ln*ud<un*ld;
    };
    if(n==2){
        for(int i=0;i<m;i++)if(!bound(a[i][0],a[i][1]))return false;
        return true;
    }
    assert(n==3);
    for(int i=0;i<m;i++)if(a[i][0]<=0){
        if(!bound(a[i][1],a[i][2]))return false;
        if(a[i][0]<0)for(int j=0;j<m;j++)if(a[j][0]>0)
            if(!bound(a[j][0]*a[i][1]-a[i][0]*a[j][1],
                      a[j][0]*a[i][2]-a[i][0]*a[j][2]))return false;
    }
    return true;
}

// Some x>=0 has x^T H x>0 iff some principal submatrix HS admits
// y>0 with HS*y>0. Maximize the quadratic on the simplex. At its
// maximizer the gradient on the positive support is constant, and
// multiplication by the maximizer gives that constant's positive sign.
bool energy(const int H[4][4]){
    for(int i=0;i<4;i++)assert(H[i][i]<=0);
    for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)
        if(H[i][j]>0 && H[i][j]*H[i][j]>H[i][i]*H[j][j])return true;
    for(int s:{7,11,13,14,15}){
        int v[4],n=0;
        for(int i=0;i<4;i++)if(s>>i&1)v[n++]=i;
        int q[4][4];
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)q[i][j]=H[v[i]][v[j]];
        if(fm(q,n))return true;
    }
    return false;
}

int test(){
    int q[4][4],pm=0;
    for(int i=0;i<4;i++)for(int j=0;j<4;j++){
        int others[3],n=0;
        for(int k=0;k<4;k++)if(k!=i&&k!=j)others[n++]=k;
        if(i==j){q[i][i]=diag[A[i][others[0]]][A[i][others[1]]][A[i][others[2]]];continue;}
        int k=others[0],l=others[1];
        q[i][j]=fo[F[A[i][j]]][F[A[i][k]]][F[A[k][j]]][F[A[i][l]]][F[A[l][j]]];
        pm=2*pm+(q[i][j]>0);
    }
    if(!strong[pm])return 0;
    if(!fm(q,4))return 1;
    int qt[4][4],H[4][4];
    for(int i=0;i<4;i++)for(int j=0;j<4;j++)qt[i][j]=q[j][i];
    // Boundary argument of turn 6: a strict four-layer Q has a
    // nonnegative inverse, hence its transpose must be strict as well.
    if(!fm(qt,4))return 2;
    for(int i=0;i<4;i++){
        H[i][i]=2*q[i][i];
        for(int j=i+1;j<4;j++){
            int u[2],n=0;for(int k=0;k<4;k++)if(i!=k&&j!=k)u[n++]=tri[A[i][k]][A[k][j]];
            H[i][j]=H[j][i]=sym[A[i][j]][u[0]][u[1]];
            assert(H[i][j]<=q[i][j]+q[j][i]);
        }
    }
    if(!energy(H))return 3;
    return 4;
}

void countone(int multiplicity){
    visited++;
    int k=test();stages[k]++;
    int ties=0,missing=0;
    Z mass=6561;
    for(int e=0;e<6;e++){
        ties+=abkey[cur[e]]==abkey[cur[0]];
        missing+=F[cur[e]]+B[cur[e]]<6;
        mass*=cnt[cur[e]];
    }
    // Count rooted at a least unordered edge. Its label has 6 choices,
    // but each underlying profile has 'ties' least edges. Accumulate x60.
    int scale=(360/ties)*multiplicity;
    patterns[k]+=scale; total[k]+=scale*mass;
    density[missing][k==4]+=scale*mass;
}

void walk(int e,int multiplicity){
    if(e==6){countone(multiplicity);return;}
    int i=ep[e][0],j=ep[e][1];
    for(int c=0;c<28;c++){
        if(abkey[c]<abkey[cur[0]] || (e==1 && F[c]>B[c]))continue;
        cur[e]=c;A[i][j]=c;A[j][i]=rev[c];
        walk(e+1,multiplicity*((e==1 && F[c]!=B[c]) ? 2:1));
    }
}

int main(){
    int h=0;
    for(int a=0;a<=6;a++)for(int b=0;b<=6-a;b++){F[h]=a;B[h]=b;code[a][b]=h++;}
    for(int c=0;c<28;c++){rev[c]=code[B[c]][F[c]];abkey[c]=7*min(F[c],B[c])+max(F[c],B[c]);}
    h=0;for(int c=0;c<28;c++)for(int d=c;d<28;d++)tri[c][d]=tri[d][c]=h++;
    assert(h==406);
    for(int a=0;a<64;a++){
        pc[a]=__builtin_popcount((unsigned)a);
        for(int g=0;g<6;g++){
            rotm[a][g]=((a<<g)|(a>>(6-g)))&63;
            if(a>>g&1)negm[a]|=1<<((6-g)%6);
        }
        if(!(a&negm[a]))ds.push_back(a);
        for(int b=0;b<64;b++)for(int g=0;g<6;g++)if(b>>g&1)addm[a][b]|=rotm[a][g];
    }
    for(int a=0;a<64;a++)for(int b=0;b<64;b++)if(!(a&b)){
        // b is MINUS the reverse offsets, sharing the forward offset frame.
        int c=code[pc[a]][pc[b]];
        cnt[c]++;edges.push_back({a,b,c});
        returns[c][addm[a][negm[b]]]=true;
    }
    for(int c=0;c<28;c++)for(int r=0;r<64;r++)
        for(int bit=1;bit<64;bit*=2)if(r&bit)returns[c][r]|=returns[c][r^bit];
    for(int x=0;x<28;x++)for(int y=0;y<28;y++)for(int z=0;z<28;z++){
        int d=-7;
        for(int r=0;r<64;r++)if(returns[x][r] && returns[y][r] && returns[z][r])
            for(int e:ds)if(!((e|addm[e][e])&~r))d=max(d,2*pc[e]-pc[r]);
        diag[x][y][z]=d;assert(-6<=d && d<=0);
    }

    // For the single ordered cell, all prospective reached supersets R
    // can be classified up to translation. Return the least attainable
    // |R| containing direct offsets and both intermediate sumsets.
    bool sumOK[7][7][64]={};
    for(int a=0;a<64;a++)for(int b=0;b<64;b++)sumOK[pc[a]][pc[b]][addm[a][b]]=true;
    for(auto &row:sumOK)for(auto &v:row)for(int r=0;r<64;r++)
        for(int bit=1;bit<64;bit*=2)if(r&bit)v[r]|=v[r^bit];
    for(int a=0;a<=6;a++)for(int b=0;b<=6;b++)for(int c=0;c<=6;c++)
    for(int d=0;d<=6;d++)for(int e=0;e<=6;e++){
        int t=7;
        for(int r=0;r<64;r++)if(pc[r]>=a && sumOK[b][c][r] && sumOK[d][e][r])t=min(t,pc[r]);
        assert(t<=6);fo[a][b][c][d][e]=2*a-t;
    }

    // For the unordered cell, a path through k contributes (E+F,U+V)
    // in the common forward frame, where E disjoint U and F disjoint V.
    // The paths through k and l use disjoint unordered pairs. Thus a pair
    // of supersets (R,S) is possible exactly when both path tests pass
    // and there are disjoint direct sets of sizes a,b in R,S respectively.
    for(auto p:edges)for(auto q:edges)
        valid[tri[p.code][q.code]][64*addm[p.f][q.f]+addm[p.b][q.b]]=true;
    for(auto &v:valid)for(int s=0;s<4096;s++)
        for(int bit=1;bit<4096;bit*=2)if(s&bit)v[s]|=v[s^bit];
    vector<int> budget;
    for(int r=0;r<64;r++)for(int s=0;s<64;s++){
        int v=64*r+s,lo=v;
        for(int k=0;k<6;k++){
            lo=min(lo,64*rotm[r][k]+rotm[s][k]);
            lo=min(lo,64*rotm[negm[r]][k]+rotm[negm[s]][k]);
        }
        if(v==lo)budget.push_back(v);
    }
    auto cost=[](int v){return pc[v/64]+pc[v%64];};
    sort(budget.begin(),budget.end(),[&](int a,int b){return cost(a)<cost(b);});
    int words=(budget.size()+63)/64;assert(words<=10);
    U via[406][10]={},direct[28][10]={};
    for(size_t i=0;i<budget.size();i++){
        int v=budget[i],r=v/64,s=v%64;U bit=U(1)<<(i%64);
        for(int p=0;p<406;p++)if(valid[p][v])via[p][i/64]|=bit;
        for(int c=0;c<28;c++)if(F[c]<=pc[r] && B[c]<=pc[s] && F[c]+B[c]<=pc[r|s])
            direct[c][i/64]|=bit;
    }
    for(int c=0;c<28;c++)for(int p=0;p<406;p++)for(int q=p;q<406;q++){
        int t=-1;
        for(int w=0;w<words;w++){
            U v=direct[c][w]&via[p][w]&via[q][w];
            if(v){t=cost(budget[64*w+__builtin_ctzll(v)]);break;}
        }
        assert(t>=0);sym[c][p][q]=sym[c][q][p]=2*(F[c]+B[c])-t;
    }
    for(int m=0;m<4096;m++){
        bool ok=true;
        for(int s=1;s<15;s++){
            bool out=false;int n=12;
            for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(i!=j){
                n--;if((s>>i&1)&&!(s>>j&1)&&(m>>n&1))out=true;
            }
            if(!out)ok=false;
        }
        strong[m]=ok;
    }
    vector<int> keys;
    for(int c=0;c<28;c++)if(F[c]<=B[c])keys.push_back(c);
    // Smallest keys cost most. Complete them first.
    sort(keys.begin(),keys.end(),[](int c,int d){return abkey[c]<abkey[d];});
    auto end=Clock::now()+chrono::seconds(240);
    int completed=0;
    for(int c:keys){
        if(Clock::now()>end)break;
        cur[0]=c;A[0][1]=c;A[1][0]=rev[c];
        walk(1,F[c]==B[c] ? 1:2);
        completed++;
    }
    printf("Completed least cardinality keys %d/%zu; normalized profiles tested %lld; "
           "simultaneous budget orbits %zu\n",completed,keys.size(),visited,budget.size());
    const char* names[]={"closed positive cut","forward infeasible","reverse infeasible",
                         "joint energy nonpositive","UNRESOLVED"};
    Z totalMass=0,totalProf=0;
    for(int i=0;i<5;i++){
        assert(total[i]%60==0 && patterns[i]%60==0);
        printf("%s: %s labeled cardinality profiles, %s named mask assignments\n",names[i],
               dec(patterns[i]/60).c_str(),dec(total[i]/60).c_str());
        totalMass+=total[i]/60;totalProf+=patterns[i]/60;
    }
    printf("Named assignments not excluded by THIS relaxation, by #incomplete cross pairs:\n");
    for(int i=0;i<=6;i++)printf("%d %s\n",i,dec(density[i][1]/60).c_str());
    if(completed==(int)keys.size()){
        Z m=6561,n=1;for(int j=0;j<6;j++){m*=729;n*=28;}
        assert(totalMass==m && totalProf==n);
        puts("All cardinality profiles covered; unresolved profiles are not hits.");
    }else printf("First unfinished least key: (%d,%d)\n",F[keys[completed]],B[keys[completed]]);
}
"""
with tempfile.TemporaryDirectory() as td:
    exe = str(pathlib.Path(td) / "cardinality")
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    assert cc
    subprocess.run([cc,"-O3","-std=c++17","-x","c++","-","-o",exe],
                   text=True,input=src,check=True)
    subprocess.run([exe],check=True)
```
