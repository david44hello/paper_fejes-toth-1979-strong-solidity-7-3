# Cryptographic Timestamp Proof — paper_fejes-toth-1979-strong-solidity-7-3 (expanded-v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_fejes-toth-1979-strong-solidity-7-3 (expanded-v2)`
- **Proof Package Generated:** `2026-12-23 15:08:11 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `33c3d1405c8fc8076901bbf6fe98ec3fb40a317a75738663f14e0045bfffa8a7`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 15:08:10 UTC** (signed by DigiCert, serial `0x6D2E81C4C889D630BBCD0D13A2BCF4DC`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 15:08 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Fejes_Toth_1979_strong_solidity_7_3_expanded_v2.pdf` | 585,043 | `44e69b6df38ee8bc5f66ea94dea016c8216af3197bc0f76d1e6225d0f077df5d` |
| `Goel_Fejes_Toth_1979_strong_solidity_7_3_expanded_v2_source.zip` | 42,939 | `c9cbc6968bd492fd7df613961ff18314ad27a15c1f03a630e579ea5b9028020b` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `33c3d1405c8fc8076901bbf6fe98ec3fb40a317a75738663f14e0045bfffa8a7`) at **`2026-12-23 15:08:10 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Fejes_Toth_1979_strong_solidity_7_3_expanded_v2.pdf.tsr` certifies `Goel_Fejes_Toth_1979_strong_solidity_7_3_expanded_v2.pdf` (SHA-256 `44e69b6df38ee8bc5f66ea94dea016c8216af3197bc0f76d1e6225d0f077df5d`) at **`2026-12-23 15:08:10 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `33c3d1405c8fc8076901bbf6fe98ec3fb40a317a75738663f14e0045bfffa8a7`) — **Pending Bitcoin confirmation — submitted 2026-12-23 15:08 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Fejes_Toth_1979_strong_solidity_7_3_expanded_v2.pdf.ots` certifies `Goel_Fejes_Toth_1979_strong_solidity_7_3_expanded_v2.pdf` (SHA-256 `44e69b6df38ee8bc5f66ea94dea016c8216af3197bc0f76d1e6225d0f077df5d`) — **Pending Bitcoin confirmation — submitted 2026-12-23 15:08 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Fejes_Toth_1979_strong_solidity_7_3_expanded_v2.pdf` and `Goel_Fejes_Toth_1979_strong_solidity_7_3_expanded_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
