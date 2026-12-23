# Cryptographic Timestamp Proof — paper_fejes-toth-1979-strong-solidity-7-3 (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_fejes-toth-1979-strong-solidity-7-3 (v3)`
- **Proof Package Generated:** `2026-12-23 04:10:02 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `a49f52ecb77514f6cfe1871482df84b1ac05bdeb3716d41bf1cdd7b689d7cc1a`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 04:09:56 UTC** (signed by DigiCert, serial `0xA419FC972B7CAD6AE585A55E742EB398`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 04:09 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Fejes_Toth_1979_strong_solidity_7_3_v3_frozen.pdf` | 450,788 | `5f4231fd81ceeb47947bc5bac8ebb3c675106a03ff81bb084bc7e383800f364e` |
| `Goel_Fejes_Toth_1979_strong_solidity_7_3_v3.tex` | 70,471 | `66e1d7ca205be1d0a9f369c1b9995e63ec3a884565731dea67992f1033fd736f` |
| `Goel_Fejes_Toth_1979_strong_solidity_7_3_v3_source.zip` | 29,499 | `03be41d126aa669d9d8944edc9d865457617e20002771a07fb0250e8b6994680` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `a49f52ecb77514f6cfe1871482df84b1ac05bdeb3716d41bf1cdd7b689d7cc1a`) at **`2026-12-23 04:09:56 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Fejes_Toth_1979_strong_solidity_7_3_v3_frozen.pdf.tsr` certifies `Goel_Fejes_Toth_1979_strong_solidity_7_3_v3_frozen.pdf` (SHA-256 `5f4231fd81ceeb47947bc5bac8ebb3c675106a03ff81bb084bc7e383800f364e`) at **`2026-12-23 04:09:56 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `a49f52ecb77514f6cfe1871482df84b1ac05bdeb3716d41bf1cdd7b689d7cc1a`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:09 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Fejes_Toth_1979_strong_solidity_7_3_v3_frozen.pdf.ots` certifies `Goel_Fejes_Toth_1979_strong_solidity_7_3_v3_frozen.pdf` (SHA-256 `5f4231fd81ceeb47947bc5bac8ebb3c675106a03ff81bb084bc7e383800f364e`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:09 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25551188
- **GitHub:** https://github.com/david44hello/paper_fejes-toth-1979-strong-solidity-7-3/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25551188`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_fejes-toth-1979-strong-solidity-7-3/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_fejes-toth-1979-strong-solidity-7-3`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_fejes-toth-1979-strong-solidity-7-3 (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Fejes_Toth_1979_strong_solidity_7_3_v3_frozen.pdf` and `Goel_Fejes_Toth_1979_strong_solidity_7_3_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
