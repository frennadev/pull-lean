//! A one-second period, the allowance taken, then the clock stepped back into
//! the previous second and forward again.
//!
//! Copy to `tests/tests/window_rewind.rs` in blueshift-gg/solana-pull-program
//! at 448b965 and run `cargo test -p pull-tests --test window_rewind`.
//! On that commit the third pull is accepted, so this test fails and the
//! merchant holds 30 USDC. After `fix-window-rewind.patch` the third pull is
//! refused and the test passes.
#![allow(clippy::result_large_err)]

use pull_tests::*;
use solana_signer::Signer;

#[test]
fn a_backwards_step_does_not_refresh_the_allowance() {
    let mut f = Fixture::new();
    let user = f.wallet(100 * USDC, 0);
    let merchant = f.wallet(0, 0);
    let m = merchant.address().to_bytes();
    let user_usdc = user.usdc.to_bytes();
    let owner = user.address();

    // At most 10 USDC each second, from NOW.
    let limits = out(&user_usdc, 10 * USDC, Some(1));
    let bytes = encode(&terms(Some(&m), None, limits, None));
    f.send(&[create(&owner, &owner, 1, &bytes)], &[&user.key])
        .unwrap();

    let take = |f: &mut Fixture| {
        let accounts = (user.usdc, f.usdc, merchant.usdc);
        let ix = pull(
            &merchant.address(),
            &owner,
            1,
            accounts,
            10 * USDC,
            None,
            TOKEN,
        );
        f.send(&[ix], &[&merchant.key])
    };

    take(&mut f).unwrap();
    f.set_time(NOW + 1);
    take(&mut f).unwrap();
    // Back into the second that was already spent.
    f.set_time(NOW);
    assert!(
        take(&mut f).is_err(),
        "balance after the backwards pull: {}",
        f.balance(&merchant.usdc)
    );
    assert_eq!(f.balance(&merchant.usdc), 20 * USDC);
}
