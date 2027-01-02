#include <cstdio>
#include <cstdint>
#include <vector>
typedef __int128 I; typedef unsigned __int128 U; typedef uint64_t u64;
const int MAXD=17, MAXR=10;
long long dpre[12], kl[12], b1[12]; long long dead=0; long double candTot[12]; long long nodes=0;
I p9[12];
// d-prefix counting (stage 3): only d-sequences, crossing by d alone
void dd(int t,int D){ for(int d=2;d<=MAXD;d++){int D2=D+d,t2=t+1; if(((I)1<<D2)>p9[t2]) dpre[t2]++; else if(t2<MAXR) dd(t2,D2);} }
u64 inv9; // inverse of 9 mod 2^64
struct Cand{int r; int D; I C; int ks[12]; int ls[12]; I bound;};
std::vector<Cand> store; const size_t CAP=4000000; long long stored=0; I maxbound=0;
int ks[12], ls[12];
void dfs(int t,int D,I C){
  for(int d=2;d<=MAXD;d++) for(int k=1;k<d;k++){
    nodes++; int l=d-k; int D2=D+d,t2=t+1; I C2=9*C+(((I)1<<k)-1)*((I)1<<D);
    ks[t]=k; ls[t]=l;
    if(((I)1<<D2)>p9[t2]){
      kl[t2]++; I gap=((I)1<<D2)-p9[t2]; I bound=C2/gap;
      if(bound>=1){ b1[t2]++;
        // class of x0 mod 2^(D2+1): x0 = 9^{-j}(2^D s - C) , j=t, s=9^{-1}(1+2^k(2^l-1)) mod 2^(d+1)
        int M=D2+1; // <=51
        u64 mod=((u64)1)<<M, mask=mod-1;
        u64 i9=inv9; u64 s=(i9*(u64)(1+(((u64)1<<k)*(((u64)1<<l)-1))))&(((u64)1<<(d+1))-1);
        u64 ip=1; for(int i=0;i<t;i++) ip*=i9;
        u64 v=((u64)((U)((U)s<<D)) - (u64)(U)C); // 2^D s - C mod 2^64
        u64 a=(ip*v)&mask;
        // count m in [1,bound], m≡a mod 2^M
        U cnt; if(a==0){ cnt=(U)bound>>M; } else { cnt= ((U)bound>=a)? (((U)bound-a)>>M)+1:0; }
        candTot[t2]+= (long double)cnt;
        if((U)bound>(U)maxbound) maxbound=bound;
        if(stored<(long long)CAP && cnt>0){ Cand c; c.r=t2;c.D=D2;c.C=C2;c.bound=bound; for(int i=0;i<t2;i++){c.ks[i]=ks[i];c.ls[i]=ls[i];} store.push_back(c);stored++; }
      }
    } else if(t2<MAXR) dfs(t2,D2,C2); else dead++;
  }
}
int main(){
  p9[0]=1; for(int i=1;i<12;i++)p9[i]=p9[i-1]*9;
  u64 x=1; for(int i=0;i<6;i++) x*=2-9*x; inv9=x; // Newton
  if(inv9*9!=1){printf("inv fail\n");return 1;}
  dd(0,0); dfs(0,0,0);
  printf("r | d-prefixes | (k,l)-expansions | bound>=1 | est. candidates (x0 in class, <=bound)\n");
  for(int r=1;r<=10;r++) printf("%d %lld %lld %lld %.3Lg\n",r,dpre[r],kl[r],b1[r],candTot[r]);
  long double tot=0; for(int r=1;r<=10;r++)tot+=candTot[r];
  printf("dead(no crossing by 10)=%lld nodes=%lld total candidates=%.4Lg maxbound=%.4Lg stored=%lld\n",dead,nodes,tot,(long double)maxbound,stored);
}
